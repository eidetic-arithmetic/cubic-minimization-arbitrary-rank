import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightMonomials
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightFit
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightIndependent

/-! A numerical interface for one grid extension. It separates matrix size, precision and extrapolation. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real


structure Scale (R : Roots) (m n D K L : ℕ) (X W U Z : ℝ) : Prop where
  hm : 0 < m
  hD : 0 < D
  hL : 0 < L
  hX : 1 ≤ X
  hW : 1 ≤ W
  radius : 16*(((m:ℝ)+n)*D) ≤ exp X
  count : (Fintype.card (Cell K L):ℝ) ≤ exp W
  cap : 2*W+K*X+64*D*L+10 ≤ U
  loss : 1000*U ≤ (D:ℝ)^2
  budget : (D:ℝ)^2*X+1000*U ≤ Z
  small : |n*R.a-m*R.b| ≤ exp (-(2*Z))

namespace Scale

variable {R : Roots} {m n D K L : ℕ} {X W U Z : ℝ}
variable (S : Scale R m n D K L X W U Z)
include S

theorem co : W + K*X + 2*(D:ℝ)*L ≤ U ∧ 2*(D:ℝ)*L + 5 ≤ U := by
  have hw := S.hW
  have hx := S.hX
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast S.hL
  have hk : 0 ≤ (K:ℝ)*X := by positivity
  have hdl : (D:ℝ) ≤ D*(L:ℝ) := le_mul_of_one_le_right (by positivity) hl
  constructor <;> linarith [S.cap,Nat.cast_nonneg (α := ℝ) D]

theorem ample : 2*(D:ℝ)+5 ≤ U := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast S.hL
  linarith [S.co.2, le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) D) hl]

theorem large : 1 ≤ U := by linarith [S.ample,Nat.cast_nonneg (α := ℝ) D]

theorem error : 1000*U ≤ Z := by
  have hx : 0 ≤ X := by linarith [S.hX]
  linarith [S.budget,show 0 ≤ (D:ℝ)^2*X by positivity]

theorem rad_pos : 1 ≤ ((m:ℝ)+n)*D := by
  exact_mod_cast (show 1 ≤ (m+n)*D from Nat.mul_pos (by have := S.hm; omega) S.hD)

theorem arg {p q : ℕ} (hp : p ≤ D) (hq : q ≤ D) : (node m n p q:ℝ) ≤ exp X :=
  (node_upper m n hp hq).trans (by linarith [S.rad_pos,S.radius])

theorem arith (c : Coeff K L) (hc : ∀ j, |(c j:ℝ)| ≤ exp W)
    {p q : ℕ} (hp : p ≤ D) (hq : q ≤ D) (hv : value R m n c p q ≠ 0) :
    exp (-(100*U)) ≤ |value R m n c p q| := by
  apply value_gap m n c S.large S.count hc
    (entry_size hp hq (by linarith [S.hX] : 0 ≤ X) (by linarith [S.radius,S.rad_pos])) _ hv
  linarith [S.cap,Nat.cast_nonneg (α := ℝ) D,show 0 ≤ (D:ℝ)*L by positivity]

theorem slope : R.a/m * (m+n:ℝ) ≤ 3 := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast S.hm
  have hdif : |n*R.a-m*R.b| ≤ 1 :=
    S.small.trans (exp_le_one_iff.mpr (by linarith [S.error,S.large]))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ)<m)]
  linarith [(abs_le.mp hdif).2,
    mul_le_mul_of_nonneg_left R.a_upper (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left R.b_upper (Nat.cast_nonneg (α := ℝ) m)]

theorem tight : 3*exp (-(200*U)) < exp (-(100*U)) := by
  rw [show -(100*U) = 100*U + -(200*U) by ring,exp_add]
  exact mul_lt_mul_of_pos_right (by linarith [S.large,add_one_le_exp (100*U)]) (exp_pos _)

end Scale

end CubicMin.Height
