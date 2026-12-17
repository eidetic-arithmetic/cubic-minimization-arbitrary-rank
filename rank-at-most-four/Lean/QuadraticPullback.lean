import CubicOrthantReduction
import CubicPolynomialEncoding
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The degree-two input class in Lemma 2.2, and its stability under the
actual affine lattice substitutions computed in Lemma 2.1. -/
namespace QuadraticPullback
open CubicPolyhedra CubicOrthantReduction IntegerMonoidCover MvPolynomial

def Low {n : ℕ} : Monomial n → Prop
  | .constant | .linear _ | .quadratic _ _ => True
  | .cubic _ _ _ => False

def IsQuadratic {n : ℕ} (f : Objective n) : Prop := ∀ t ∈ f, Low t.2

theorem term_low {n : ℕ} (i j : Option (Fin n)) : Low (term i j none) := by
  cases i <;> cases j <;> trivial

theorem expand_low {n : ℕ} (q : ℚ) (a b : List (Factor n)) :
    IsQuadratic (expand3 q a b (unitFactor n)) := by
  intro t ht
  obtain ⟨u,_,v,_,w,hw,rfl⟩ := by
    simpa only [expand3,List.mem_flatMap,List.mem_map] using ht
  have : w=(1,none) := List.mem_singleton.mp hw
  subst w
  exact term_low _ _

theorem pullback_quadratic {n : ℕ} (c : Cell n) (f : Objective n) (hf : IsQuadratic f) :
    IsQuadratic (pullback c f) := by
  intro t ht
  obtain ⟨⟨r,m⟩,hm,ht⟩ := List.mem_flatMap.mp ht
  have h := hf _ hm
  cases m with
  | constant =>
    have hh : t=(r,.constant) := List.mem_singleton.mp ht
    rw [hh]; trivial
  | linear i => exact expand_low _ _ _ t ht
  | quadratic i j => exact expand_low _ _ _ t ht
  | cubic i j k => exact False.elim h

theorem encoding_sound {n : ℕ} (f : Objective n) (hf : IsQuadratic f) :
    (asPolynomial f).totalDegree ≤ 2 := by
  induction f with
  | nil => simp [asPolynomial]
  | cons t ts ih =>
    obtain ⟨q,m⟩ := t
    have hm := hf _ List.mem_cons_self
    have hd : m.asPolynomial.totalDegree ≤ 2 := by
      cases m with
      | constant => simp [Monomial.asPolynomial]
      | linear i => simp [Monomial.asPolynomial]
      | quadratic i j => exact (totalDegree_mul (X i) (X j)).trans (by simp)
      | cubic i j k => exact False.elim hm
    change (C q*m.asPolynomial+asPolynomial ts).totalDegree≤2
    apply (totalDegree_add _ _).trans
    apply max_le ((totalDegree_mul _ _).trans (by simpa only [totalDegree_C,zero_add] using hd))
    exact ih (fun t ht => hf _ (List.mem_cons_of_mem _ ht))

theorem low_monomial_encoding {n : ℕ} (s : Fin n →₀ ℕ) (hs : s.sum (fun _ m => m) ≤ 2) :
    ∃ m : Monomial n, Low m ∧ m.asPolynomial=monomial s (1:ℚ) := by
  let l := (Finsupp.toMultiset s).toList
  have hlen : l.length ≤ 2 := by
    simpa only [l,Multiset.length_toList,Finsupp.card_toMultiset] using hs
  have he : powers l=s := by
    have hh := (powers_multiset l).trans (Multiset.coe_toList _)
    simpa using congrArg Multiset.toFinsupp hh
  rw [← he,← powers_product]
  generalize l=xs at hlen ⊢
  cases xs with
  | nil => exact ⟨.constant,trivial,rfl⟩
  | cons i xs =>
    cases xs with
    | nil => exact ⟨.linear i,trivial,by simp [Monomial.asPolynomial]⟩
    | cons j xs =>
      cases xs with
      | nil => exact ⟨.quadratic i j,trivial,by simp [Monomial.asPolynomial]⟩
      | cons k xs => simp at hlen

theorem encoding_complete {n : ℕ} (p : MvPolynomial (Fin n) ℚ) (hp : p.totalDegree ≤ 2) :
    ∃ f : Objective n, IsQuadratic f ∧ asPolynomial f=p := by
  classical
  have hsum (S : Finset (Fin n →₀ ℕ)) (hs : S ⊆ p.support) :
      ∃ f : Objective n, IsQuadratic f ∧ asPolynomial f = ∑ s ∈ S, monomial s (coeff s p) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp [IsQuadratic],by simp [asPolynomial]⟩
    | @insert s S hnot ih =>
      obtain ⟨m,hl,hm⟩ := low_monomial_encoding s ((le_totalDegree (hs (Finset.mem_insert_self _ _))).trans hp)
      obtain ⟨f,hf,he⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
      refine ⟨(coeff s p,m)::f,?_,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact hl
        · exact hf t ht
      · change C (coeff s p)*m.asPolynomial + asPolynomial f=_
        rw [Finset.sum_insert hnot,hm,he,C_mul_monomial,mul_one]
  simpa only [support_sum_monomial_coeff] using hsum p.support (Finset.Subset.refl _)

def keep {n : ℕ} : Monomial n → Bool
  | .constant | .linear _ | .quadratic _ _ => true
  | .cubic _ _ _ => false

/-- Discard cubic terms. This is also sound for any input presentation
whose cubic terms cancel after collection in the commutative polynomial ring. -/
def quadraticPart {n : ℕ} (f : Objective n) : Objective n := f.filter (fun t => keep t.2)

theorem quadraticPart_low {n : ℕ} (f : Objective n) : IsQuadratic (quadraticPart f) := by
  rintro ⟨q,m⟩ h
  have hk := (List.mem_filter.mp h).2
  cases m <;> simp_all [keep,Low]

theorem cubic_component {n : ℕ} (m : Monomial n) :
    homogeneousComponent 3 m.asPolynomial = if keep m then 0 else m.asPolynomial := by
  cases m with
  | constant =>
    simpa [keep,Monomial.asPolynomial] using
      (homogeneousComponent_of_mem (m:=3) (isHomogeneous_one (Fin n) ℚ))
  | linear i =>
    simpa [keep,Monomial.asPolynomial] using
      (homogeneousComponent_of_mem (m:=3) (isHomogeneous_X ℚ i))
  | quadratic i j =>
    simpa [keep,Monomial.asPolynomial] using
      (homogeneousComponent_of_mem (m:=3) ((isHomogeneous_X ℚ i).mul (isHomogeneous_X ℚ j)))
  | cubic i j k =>
    simpa [keep,Monomial.asPolynomial] using
      (homogeneousComponent_of_mem (m:=3)
        (((isHomogeneous_X ℚ i).mul (isHomogeneous_X ℚ j)).mul (isHomogeneous_X ℚ k)))

theorem quadraticPart_decomposition {n : ℕ} (f : Objective n) :
    asPolynomial (quadraticPart f) + homogeneousComponent 3 (asPolynomial f) = asPolynomial f := by
  induction f with
  | nil => simp [quadraticPart,asPolynomial]
  | cons t ts ih =>
    obtain ⟨q,m⟩ := t
    have he : asPolynomial ((q,m)::ts) = C q*m.asPolynomial+asPolynomial ts := by rfl
    rw [he,map_add,homogeneousComponent_C_mul,cubic_component]
    cases hk : keep m with
    | false =>
      have hs : quadraticPart ((q,m)::ts) = quadraticPart ts := by simp [quadraticPart,hk]
      simp only [hk,Bool.false_eq_true,if_false,hs]
      rw [← add_assoc,add_comm (asPolynomial _) (C q*_ ),add_assoc,ih]
    | true =>
      have hs : quadraticPart ((q,m)::ts) = (q,m)::quadraticPart ts := by simp [quadraticPart,hk]
      simp only [hk,if_true,mul_zero,zero_add,hs]
      change (C q*m.asPolynomial+asPolynomial (quadraticPart ts)) + _ = _
      rw [add_assoc,ih]

theorem quadraticPart_eq {n : ℕ} (f : Objective n) (hf : (asPolynomial f).totalDegree≤2) :
    asPolynomial (quadraticPart f) = asPolynomial f := by
  have h := homogeneousComponent_eq_zero 3 (asPolynomial f) (by omega)
  simpa only [h,add_zero] using quadraticPart_decomposition f

theorem quadraticPart_eval {n : ℕ} (f : Objective n) (hf : (asPolynomial f).totalDegree≤2)
    (x : Point n) : evaluate (quadraticPart f) x = evaluate f x := by
  rw [← polynomial_semantics,← polynomial_semantics,quadraticPart_eq f hf]

def indices {n : ℕ} : Monomial n → List (Fin n)
  | .constant => []
  | .linear i => [i]
  | .quadratic i j => [i,j]
  | .cubic i j k => [i,j,k]

theorem powers_eq_iff {n : ℕ} (a b : List (Fin n)) : powers a=powers b ↔ a.Perm b := by
  rw [← Multiset.coe_eq_coe,← powers_multiset,← powers_multiset]
  constructor
  · exact congrArg _
  · intro h; simpa using congrArg Multiset.toFinsupp h

theorem mono_eq {n : ℕ} (m : Monomial n) :
    m.asPolynomial = monomial (powers (indices m)) (1:ℚ) := by
  rw [← powers_product]
  cases m <;> simp [indices,Monomial.asPolynomial,mul_assoc]

/-- The aggregate coefficient of a cubic monomial in commutative coordinates. -/
def cubicCoeff {n : ℕ} (l : List (Fin n)) (f : Objective n) : ℚ :=
  (f.map fun t => if !keep t.2 && decide ((indices t.2).Perm l) then t.1 else 0).sum

theorem cubicCoeff_eq {n : ℕ} (l : List (Fin n)) (f : Objective n) :
    cubicCoeff l f = coeff (powers l) (homogeneousComponent 3 (asPolynomial f)) := by
  induction f with
  | nil => simp [cubicCoeff,asPolynomial]
  | cons t ts ih =>
    obtain ⟨q,m⟩ := t
    change _ + cubicCoeff l ts =
      coeff _ (homogeneousComponent 3 (C q*m.asPolynomial+asPolynomial ts))
    rw [map_add,coeff_add,ih,homogeneousComponent_C_mul,cubic_component,coeff_C_mul]
    congr 1
    cases hk : keep m with
    | true => simp [hk]
    | false =>
      rw [mono_eq,if_neg (by decide : ¬false=true),coeff_monomial]
      by_cases h : (indices m).Perm l <;> simp [hk,h,powers_eq_iff]

/-- Test every monomial occurring in the list, with permutations and repeated
indices identified before testing its coefficient. -/
def degreeTest {n : ℕ} (f : Objective n) : Bool :=
  f.all (fun t => decide (cubicCoeff (indices t.2) f=0))

theorem cubic_component_support {n : ℕ} (d : Fin n →₀ ℕ) (f : Objective n)
    (h : ∀ t ∈ f, powers (indices t.2) ≠ d) :
    coeff d (homogeneousComponent 3 (asPolynomial f))=0 := by
  induction f with
  | nil => simp [asPolynomial]
  | cons t ts ih =>
    obtain ⟨q,m⟩ := t
    have hm := h _ List.mem_cons_self
    have ht := ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))
    change coeff d (homogeneousComponent 3 (C q*m.asPolynomial+asPolynomial ts))=0
    rw [map_add,coeff_add,ht,add_zero,homogeneousComponent_C_mul,cubic_component,coeff_C_mul]
    cases hk : keep m <;> simp [mono_eq,hm]

theorem degreeTest_correct {n : ℕ} (f : Objective n) :
    degreeTest f=true ↔ (asPolynomial f).totalDegree≤2 := by
  simp only [degreeTest,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    have hz : homogeneousComponent 3 (asPolynomial f)=0 := by
      ext d
      rw [coeff_zero]
      by_cases he : ∃ t ∈ f, powers (indices t.2)=d
      · obtain ⟨t,ht,rfl⟩ := he
        rw [← cubicCoeff_eq]; exact h t ht
      · apply cubic_component_support
        intro t ht hs; exact he ⟨t,ht,hs⟩
    have hd := quadraticPart_decomposition f
    rw [hz,add_zero] at hd
    rw [← hd]
    exact encoding_sound _ (quadraticPart_low _)
  · intro h t _
    rw [cubicCoeff_eq,homogeneousComponent_eq_zero 3 (asPolynomial f) (by omega),coeff_zero]

end QuadraticPullback
