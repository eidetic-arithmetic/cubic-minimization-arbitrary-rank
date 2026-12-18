import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightApprox
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightDiscEstimate

/-! Complex extension and the growth estimate on the outer circle. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real


noncomputable def line (R : Roots) (m : ℕ) {K L : ℕ} (c : Coeff K L) (z : ℂ) : ℂ :=
  ∑ j : Cell K L, (c j:ℂ) * z^j.1.val *
    Complex.exp (((j.2.val*(R.a/m):ℝ):ℂ)*z)

theorem line_entire (R : Roots) (m : ℕ) {K L : ℕ} (c : Coeff K L) :
    Differentiable ℂ (line R m c) := by
  unfold line
  fun_prop

theorem line_real (R : Roots) (m : ℕ) {K L : ℕ} (c : Coeff K L) (x : ℝ) :
    line R m c x = (curve R m c x:ℂ) := by
  simp only [line,curve,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_intCast,Complex.ofReal_pow]

namespace Scale

variable {R : Roots} {m n D K L : ℕ} {X W U Z : ℝ}
variable (S : Scale R m n D K L X W U Z)
include S

private theorem growth {l : ℕ} (hl : l ≤ L) {z : ℂ}
    (hz : ‖z‖ = 16*(((m:ℝ)+n)*D)) :
    ‖Complex.exp (((l*(R.a/m):ℝ):ℂ)*z)‖ ≤ exp (48*(D:ℝ)*L) := by
  have ha := R.a_pos
  have hm := S.hm
  refine (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),hz]
  have hl' : (l:ℝ) ≤ L := by exact_mod_cast hl
  linarith [mul_le_mul_of_nonneg_right S.slope (show 0 ≤ (D:ℝ)*l by positivity),
    mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α := ℝ) D)]

theorem outer (c : Coeff K L) (hc : ∀ j, |(c j:ℝ)| ≤ exp W)
    (z : ℂ) (hz : ‖z‖ = 16*(((m:ℝ)+n)*D)) : ‖line R m c z‖ ≤ exp U := by
  unfold line
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Cell K L, exp W * exp (K*X) * exp (48*(D:ℝ)*L) := by
      apply Finset.sum_le_sum
      intro j _
      have h1 := pow_exp (norm_nonneg z) (hz.le.trans S.radius) j.1.val
      have h2 : (j.1.val:ℝ) ≤ K := by exact_mod_cast j.1.isLt.le
      have hx : 0 ≤ X := by linarith [S.hX]
      rw [norm_mul,norm_mul,norm_pow,Complex.norm_intCast]
      exact mul_le_mul (mul_le_mul (hc j)
          (h1.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hx)))
          (pow_nonneg (norm_nonneg _) _) (exp_pos _).le)
        (S.growth j.2.isLt.le hz) (norm_nonneg _) (by positivity)
    _ ≤ exp W * (exp W * exp (K*X) * exp (48*(D:ℝ)*L)) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right S.count (by positivity)
    _ ≤ exp U := by
      rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
      linarith [S.cap,show 0 ≤ (D:ℝ)*L by positivity]

end Scale

end CubicMin.Height
