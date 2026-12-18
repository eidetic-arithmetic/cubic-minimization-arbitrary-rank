import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightNear

/-! Near agreement between the integer evaluation and the real auxiliary exponential polynomial. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real


noncomputable def curve (R : Roots) (m : ℕ) {K L : ℕ} (c : Coeff K L) (x : ℝ) : ℝ :=
  ∑ j : Cell K L, (c j:ℝ) * x^j.1.val * exp (j.2.val*(R.a/m)*x)

namespace Scale

variable {R : Roots} {m n D K L : ℕ} {X W U Z : ℝ}
variable (S : Scale R m n D K L X W U Z)
include S

theorem close_curve (c : Coeff K L) (hc : ∀ j, |(c j:ℝ)| ≤ exp W)
    {p q : ℕ} (hp : p ≤ D) (hq : q ≤ D) :
    |value R m n c p q - curve R m c (node m n p q)| ≤ exp (-Z) := by
  unfold value curve
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hX : 0 ≤ X := by linarith [S.hX]
  let x : ℝ := node m n p q
  have hx : 0 ≤ x := Nat.cast_nonneg _
  calc
    _ ≤ ∑ _j : Cell K L, exp W * exp (K*X) * exp (-Z-U) := by
      apply Finset.sum_le_sum
      intro j _
      have h1 := pow_exp hx (S.arg hp hq) j.1.val
      have h2 : (j.1.val:ℝ) ≤ K := by exact_mod_cast j.1.isLt.le
      rw [← mul_sub,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hx _)]
      exact mul_le_mul (mul_le_mul (hc j)
          (h1.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hX)))
          (pow_nonneg hx _) (exp_pos _).le)
        (S.close_power hp hq j.2.isLt.le) (abs_nonneg _) (by positivity)
    _ ≤ exp W * (exp W * exp (K*X) * exp (-Z-U)) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right S.count (by positivity)
    _ ≤ exp (-Z) := by
      rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
      linarith [S.cap,show 0 ≤ (D:ℝ)*L by positivity]

end Scale

end CubicMin.Height
