import CubicPolyhedra
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Multiset

/-! The sparse input language denotes exactly the rational multivariable
polynomials of total degree at most three. Repeated variables and the zero
polynomial are included. -/
namespace CubicPolyhedra
open MvPolynomial

noncomputable def powers {n : ℕ} : List (Fin n) → (Fin n →₀ ℕ)
  | [] => 0
  | i::is => Finsupp.single i 1 + powers is

theorem powers_multiset {n : ℕ} (l : List (Fin n)) :
    Finsupp.toMultiset (powers l) = (l : Multiset (Fin n)) := by
  induction l with
  | nil => rfl
  | cons i is ih => simp only [powers,Finsupp.toMultiset_add,Finsupp.toMultiset_single,one_nsmul,ih]; rfl

theorem powers_product {n : ℕ} (l : List (Fin n)) :
    (l.map (X (R:=ℚ))).prod = monomial (powers l) 1 := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,List.prod_cons,ih,powers]
    rw [add_comm (Finsupp.single i 1),monomial_add_single,pow_one,mul_comm]

theorem monomial_encoding {n : ℕ} (s : Fin n →₀ ℕ) (h : s.sum (fun _ m => m) ≤ 3) :
    ∃ m : Monomial n, m.asPolynomial = MvPolynomial.monomial s (1:ℚ) := by
  let l := (Finsupp.toMultiset s).toList
  have hlen : l.length ≤ 3 := by
    simpa only [l,Multiset.length_toList,Finsupp.card_toMultiset] using h
  have hs : powers l=s := by
    have hh : Finsupp.toMultiset (powers l)=Finsupp.toMultiset s :=
      (powers_multiset l).trans (Multiset.coe_toList _)
    simpa using congrArg Multiset.toFinsupp hh
  rw [← hs,← powers_product]
  generalize l=xs at hlen ⊢
  cases xs with
  | nil => exact ⟨.constant,rfl⟩
  | cons i xs =>
    cases xs with
    | nil => exact ⟨.linear i,by simp [Monomial.asPolynomial]⟩
    | cons j xs =>
      cases xs with
      | nil => exact ⟨.quadratic i j,by simp [Monomial.asPolynomial]⟩
      | cons k xs =>
        cases xs with
        | nil => exact ⟨.cubic i j k,by simp [Monomial.asPolynomial,mul_assoc]⟩
        | cons z zs => simp at hlen

theorem encoding_complete {n : ℕ} (p : MvPolynomial (Fin n) ℚ) (hp : p.totalDegree ≤ 3) :
    ∃ f : Objective n, asPolynomial f=p := by
  classical
  have hsum (S : Finset (Fin n →₀ ℕ)) (hs : S ⊆ p.support) :
      ∃ f : Objective n, asPolynomial f = ∑ s ∈ S, monomial s (coeff s p) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp [asPolynomial]⟩
    | @insert s S hnot ih =>
      obtain ⟨m,hm⟩ := monomial_encoding s ((le_totalDegree (hs (Finset.mem_insert_self _ _))).trans hp)
      obtain ⟨f,hf⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
      refine ⟨(coeff s p,m)::f,?_⟩
      change C (coeff s p)*m.asPolynomial + asPolynomial f=_
      rw [Finset.sum_insert hnot,hm,hf,C_mul_monomial,mul_one]
  simpa only [support_sum_monomial_coeff] using hsum p.support (Finset.Subset.refl _)

theorem encoding_sound {n : ℕ} (f : Objective n) : (asPolynomial f).totalDegree ≤ 3 := by
  have h (m : Monomial n) : m.asPolynomial.totalDegree≤3 := by
    cases m with
    | constant => simp [Monomial.asPolynomial]
    | linear i => simp [Monomial.asPolynomial]
    | quadratic i j => exact (totalDegree_mul (X i) (X j)).trans (by simp)
    | cubic i j k =>
      apply (totalDegree_mul (X (R:=ℚ) i*X j) (X k)).trans
      have h₂ := totalDegree_mul (X (R:=ℚ) i) (X j)
      simp only [totalDegree_X] at h₂ ⊢
      omega
  induction f with
  | nil => simp [asPolynomial]
  | cons v vs ih =>
    rcases v with ⟨a,m⟩
    change (C a*m.asPolynomial+asPolynomial vs).totalDegree≤3
    apply (totalDegree_add _ _).trans
    exact max_le ((totalDegree_mul _ _).trans (by simpa only [totalDegree_C,zero_add] using h m)) ih

end CubicPolyhedra
