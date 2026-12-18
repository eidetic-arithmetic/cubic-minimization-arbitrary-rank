import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightScale

/-! The extrapolated values, including the original perturbation, are smaller than the arithmetic gap. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real

namespace Scale

variable {R : Roots} {m n D K L : ℕ} {X W U Z : ℝ}
variable (S : Scale R m n D K L X W U Z)
include S

theorem saving :
    (1/2:ℝ)^(D^2)*exp U + (8*(((m:ℝ)+n)*D))^(D^2)*exp (-Z) + exp (-Z)
      < exp (-(100*U)) := by
  have hlog : (1/2:ℝ) ≤ exp (-(1/2)) := by
    calc
      _ = exp (-(log 2)) := by rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 2),one_div]
      _ ≤ _ := exp_le_exp.mpr (neg_le_neg ln_two_lower)
  have h1 : (1/2:ℝ)^(D^2)*exp U ≤ exp (-(200*U)) := by
    refine (mul_le_mul_of_nonneg_right (pow_exp (by norm_num) hlog (D^2))
      (exp_pos U).le).trans ?_
    rw [← exp_add,exp_le_exp,Nat.cast_pow]
    linarith [S.loss,S.large]
  have hrad : 8*(((m:ℝ)+n)*D) ≤ exp X := by linarith [S.radius,S.rad_pos]
  have h2 : (8*(((m:ℝ)+n)*D))^(D^2)*exp (-Z) ≤ exp (-(200*U)) := by
    refine (mul_le_mul_of_nonneg_right (pow_exp (by positivity) hrad (D^2))
      (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp,Nat.cast_pow]
    linarith [S.budget,S.large]
  have h3 : exp (-Z) ≤ exp (-(200*U)) :=
    exp_le_exp.mpr (by linarith [S.error,S.large])
  linarith [S.tight]

end Scale

end CubicMin.Height
