import CubicUnitClusters
import Mathlib.NumberTheory.Height.Basic

/-! A finite family of unit monomials. For negative exponents the
inverse column has its own projective height. No degree-dependent
height estimate enters here. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.UnitEstimate
open Finset Height

structure Table (K ι J : Type) [Field K] where
  a : ι → Kˣ
  b : J → ι → Kˣ

variable {K ι J κ : Type} [Field K] [Fintype J]
def size (z : J → ℤ) : ℝ := 1 + ∑ j, |(z j : ℝ)|

theorem one_size (z : J → ℤ) : 1 ≤ size z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem pos_size (z : J → ℤ) : 0 < size z := zero_lt_one.trans_le (one_size _)

theorem le_size (z : J → ℤ) (i) : |(z i : ℝ)| ≤ size z :=
  (Finset.single_le_sum (f := fun j => |(z j : ℝ)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

namespace Table
variable (t : Table K ι J)

def val (z : J → ℤ) (i : ι) : Kˣ := t.a i * ∏ j, t.b j i ^ (z j)
def vec (z : J → ℤ) : ι → K := fun i => t.val z i

def gather (w : κ → ι) (c : κ → Kˣ) : Table K κ J :=
  ⟨fun i => c i * t.a (w i),fun j i => t.b j (w i)⟩

theorem gather_val (w : κ → ι) (c : κ → Kˣ) (z : J → ℤ) (i) :
    (t.gather w c).val z i = c i * t.val z (w i) := by
  simp only [gather,val,mul_assoc]

theorem eval (z : J → ℤ) (i) :
    t.vec z i = (t.a i : K) * ∏ j, (t.b j i : K) ^ z j := by
  unfold vec val
  rw [Units.val_mul]
  congr 1
  change (Units.coeHom K) _ = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => Units.val_zpow_eq_zpow_val _ _

theorem expand (z : J → ℤ) :
    t.vec z = (fun i => (t.a i : K)) * ∏ j, (fun i => (t.b j i : K) ^ z j) := by
  funext i
  rw [eval,Pi.mul_apply,Finset.prod_apply]

variable [Fintype ι] [AdmissibleAbsValues K]

theorem signed_pow (x : ι → K) (n : ℤ) :
    logHeight (fun i => x i ^ n) ≤ |(n:ℝ)| *
      (|logHeight x| + |logHeight (fun i => (x i)⁻¹)|) := by
  cases n with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast,Int.cast_natCast,zpow_natCast]
    change logHeight (x ^ n) ≤ _
    rw [logHeight_pow,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  | negSucc n =>
    simp only [Int.negSucc_eq,← Nat.cast_succ,Int.cast_neg,Int.cast_natCast,abs_neg,zpow_neg,
      zpow_natCast,← inv_pow]
    change logHeight ((fun i => (x i)⁻¹) ^ (n+1)) ≤ _
    rw [logHeight_pow,abs_of_nonneg (Nat.cast_nonneg (n+1) : (0:ℝ) ≤ ((n+1:ℕ):ℝ))]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (n+1))
    exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))

omit [Fintype J] in
theorem prod_bound (f : J → ι → K) (s : Finset J) :
    logHeight (∏ j ∈ s, f j) ≤ ∑ j ∈ s, logHeight (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,logHeight_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj]
    exact (logHeight_mul_le ..).trans (add_le_add le_rfl ih)

theorem height : ∃ C : ℝ, 0 < C ∧ ∀ z, logHeight (t.vec z) ≤ C * size z := by
  let d := fun j => |logHeight (fun i => (t.b j i : K))| +
    |logHeight (fun i => (t.b j i : K)⁻¹)|
  let B := |logHeight (fun i => (t.a i : K))|
  have hd (j) : 0 ≤ d j := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hu : 0 ≤ ∑ j, d j := Finset.sum_nonneg fun j _ => hd j
  let C := 1 + B + ∑ j, d j
  have hB : 0 ≤ B := abs_nonneg _
  have hC : 0 < C := by unfold C;linarith
  refine ⟨C,hC,fun z => ?_⟩
  rw [expand]
  apply (logHeight_mul_le ..).trans
  rw [size,mul_add,mul_one,Finset.mul_sum]
  refine add_le_add ((le_abs_self _).trans (show B ≤ C by unfold C;linarith)) ?_
  apply (prod_bound _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm C]
  apply (signed_pow (fun i => (t.b j i : K)) (z j)).trans
  exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := d) (fun i _ => hd i)
    (Finset.mem_univ j)).trans (show ∑ i, d i ≤ C by unfold C;linarith)) (abs_nonneg _)

end Table
#print axioms Table.height
end CubicMin.UnitEstimate
