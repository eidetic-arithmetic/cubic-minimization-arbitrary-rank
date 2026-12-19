import CubicExplicitStatement
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Use unnormalized logarithmic heights over one fixed number field throughout. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {ι κ : Type} [Fintype ι] [Fintype κ]


open EffectiveSubspace.Arithmetic.Roth.Subspace

theorem tuple_bound (x : ι → K) : logHeight x ≤ ∑ i, logHeight₁ (x i) := by
  let y : ι → Fin 2 → K := fun i => ![x i, 1]
  have hn (i) : y i ≠ 0 := fun h => one_ne_zero (α := K) (congrFun h 1)
  have he := logHeight_fun_prod_eq (ι := fun _ : ι => Fin 2) hn
  simp only [logHeight₁_eq_logHeight]
  change _ ≤ ∑ i, logHeight (y i)
  rw [← he]
  let f : ι → ι → Fin 2 := fun j i => if i = j then 0 else 1
  convert logHeight_comp_le f (fun I : ι → Fin 2 => ∏ i, y i (I i)) using 2
  funext j
  rw [Function.comp_apply]
  refine Eq.trans (Fintype.prod_ite_eq' j x).symm ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i = j <;> simp [y,f,h]

theorem ratio_bound (x : ι → K) (i j) : logHeight₁ (x i / x j) ≤ logHeight x := by
  rw [logHeight₁_div_eq_logHeight]
  convert logHeight_comp_le ![i,j] x using 2
  funext t
  fin_cases t <;> rfl

theorem at_place (x : K) (v : InfinitePlace K) : Real.log (v x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  apply le_add_of_le_of_nonneg _ (finsum_nonneg fun _ => Real.posLog_nonneg)
  apply le_trans _ (Finset.single_le_sum (f := fun w : InfinitePlace K =>
    (w.mult : ℝ) * (w x).posLog) (fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
    (Finset.mem_univ v))
  exact (le_max_right 0 _).trans (le_mul_of_one_le_left Real.posLog_nonneg
    (Nat.one_le_cast.mpr InfinitePlace.mult_pos))

theorem at_inverse {x : K} (v : InfinitePlace K) :
    -(logHeight₁ x) ≤ Real.log (v x) := by
  have h := at_place x⁻¹ v
  rw [logHeight₁_inv,map_inv₀,Real.log_inv] at h
  exact neg_le.mp h

theorem place_le {x : K} {b : ℕ} (h : logHeight₁ x ≤ b) (v : InfinitePlace K) :
    v x ≤ (3:ℝ)^b := by
  by_cases he : x = 0
  · simp [he]
  apply (Real.log_le_log_iff (InfinitePlace.pos_iff.mpr he) (by positivity : 0 < (3:ℝ)^b)).mp
  rw [Real.log_pow]
  apply (at_place x v).trans (h.trans _)
  apply le_mul_of_one_le_right (Nat.cast_nonneg _)
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le

theorem realDegree (K : Type) [Field K] [NumberField K] :
    1 ≤ (finrank ℚ K : ℝ) := Nat.one_le_cast.mpr (Module.finrank_pos)

theorem absolute_eq {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    affineHeight x = logHeight x / (finrank ℚ K : ℝ) := by
  rw [affineHeight,logHeight_eq_log_mulHeight,NumberField.mulHeight_eq hx]
  rfl

theorem absolute_cancel {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    (finrank ℚ K : ℝ) * affineHeight x = logHeight x := by
  rw [absolute_eq hx,mul_div_cancel₀ _ (by exact_mod_cast Module.finrank_pos.ne')]

theorem form_bound {n : ℕ} (x : Fin n → K) : formHeight x ≤ ∑ i, logHeight₁ (x i) := by
  have h : (Fin.cons 1 x : Fin (n+1) → K) ≠ 0 := fun e => one_ne_zero (α := K) (congrFun e 0)
  rw [formHeight,absolute_eq h]
  apply (div_le_self (logHeight_nonneg _) (realDegree K)).trans
  apply (tuple_bound _).trans
  simp [Fin.sum_univ_succ]

#print axioms tuple_bound
#print axioms ratio_bound
#print axioms at_place
#print axioms absolute_cancel
#print axioms form_bound
end CubicMin.Explicit
