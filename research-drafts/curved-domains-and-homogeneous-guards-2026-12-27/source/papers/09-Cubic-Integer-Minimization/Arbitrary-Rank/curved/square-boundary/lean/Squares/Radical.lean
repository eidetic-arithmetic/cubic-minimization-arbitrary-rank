import Squares.Selection

/-!
A polynomial null direction for an eventually semidefinite family lies
in the polynomial radical. We use one explicit polynomial test vector.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter

variable {I K : Type} [Fintype K] [Fintype I]

theorem pair_comm {H : Matrix K K ℤ[X]} (hs : ∀ i j, H i j = H j i)
    (u v : K → ℤ[X]) : pair H u v = pair H v u := by
  unfold pair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i]
  ring

theorem pair_add (H : Matrix K K ℤ[X]) (a b c : K → ℤ[X]) :
    pair H (a+b) c = pair H a c + pair H b c := by
  simp only [pair,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem pair_scale (H : Matrix K K ℤ[X]) (a : ℤ[X]) (u v : K → ℤ[X]) :
    pair H (a • u) v = a * pair H u v := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

theorem expand {H : Matrix K K ℤ[X]} (hs : ∀ i j, H i j = H j i) (u v : K → ℤ[X]) :
    pair H (u+v) (u+v) = pair H u u + 2*pair H u v + pair H v v := by
  rw [pair_add, pair_comm hs u (u+v), pair_comm hs v (u+v), pair_add, pair_add,
    pair_comm hs v u]
  ring

theorem cross_test {a b : ℤ} (ha : 0 ≤ a) (hb : b ≠ 0) :
    a + 2 * (-(a+1)*b*b) < 0 := by
  have h1 : 1 ≤ b^2 := by
    rcases lt_or_gt_of_ne hb with hn|hp
    · have : b ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ b := hp
      nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ a+1 by omega)
  linarith only [h2,ha]

def Pointwise (H : Matrix K K ℤ[X]) :=
  ∀ v, ∀ᶠ x in atTop, 0 ≤ eval x (pair H v v)

theorem Pointwise.radical {H : Matrix K K ℤ[X]} (hs : ∀ i j, H i j = H j i)
    (hp : Pointwise H) {v : K → ℤ[X]} (hv : pair H v v = 0)
    (u : K → ℤ[X]) : pair H v u = 0 := by
  let a := pair H u u
  let b := pair H v u
  let p := -(a+1)*b
  have h1 (w : K → ℤ[X]) : ∀ᶠ x in atTop, 0 ≤ eval x (pair H w w) :=
    hp w
  have eq : pair H (u+p • v) (u+p • v) = a + 2*(p*b) := by
    rw [expand hs,pair_comm hs u (p • v),pair_scale,pair_scale,
      pair_comm hs v (p • v),pair_scale,hv]
    simp [a,b]
  by_contra nz
  obtain ⟨x,⟨hu,hw⟩,hn⟩ :=
    (((h1 u).and (h1 (u+p • v))).and (eventually_ne nz)).exists
  rw [eq] at hw
  simp only [p,eval_add,eval_mul,eval_neg,eval_one,eval_ofNat] at hw
  exact (cross_test hu hn).not_ge hw

theorem radical {H : Matrix K K ℤ[X]} (hs : ∀ i j, H i j = H j i)
    (hp : PositiveTail H) {v : K → ℤ[X]} (hv : pair H v v = 0)
    (u : K → ℤ[X]) : pair H v u = 0 :=
  Pointwise.radical hs hp.family.nonnegative hv u

def plin (b v : K → ℤ[X]) := ∑ i, b i * v i

theorem plin_add (b u v : K → ℤ[X]) : plin b (u+v) = plin b u + plin b v := by
  simp only [plin,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem plin_scale (b v : K → ℤ[X]) (p : ℤ[X]) : plin b (p • v) = p * plin b v := by
  simp only [plin,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem plin_comb (b : K → ℤ[X]) (v : I → K → ℤ[X]) (a : I → ℤ[X]) :
    plin b (combination v a) = ∑ i, a i * plin b (v i) := by
  simp only [plin,combination,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

end Squares.One
