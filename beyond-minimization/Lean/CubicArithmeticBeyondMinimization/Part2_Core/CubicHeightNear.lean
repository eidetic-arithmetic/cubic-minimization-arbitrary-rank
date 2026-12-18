import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightScale

/-! The real values of each multiplicative monomial are exponentially close to a function of one integer. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real

namespace Scale

variable {R : Roots} {m n D K L : ℕ} {X W U Z : ℝ}
variable (S : Scale R m n D K L X W U Z)
include S

private theorem near_calc {v w : ℝ} (hv : v ≤ U) (h : |v-w| ≤ exp (U-2*Z)) :
    |exp v - exp w| ≤ exp (-Z-U) := by
  have hh : exp (U-2*Z) ≤ 1/2 := by
    rw [exp_sub,div_le_iff₀ (exp_pos _)]
    have htwo : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
    have h₁ : exp 1*exp U ≤ exp (2*Z) := by
      rw [← exp_add,exp_le_exp]
      linarith [S.large,S.error]
    linarith [mul_le_mul_of_nonneg_right htwo (exp_pos U).le]
  refine (exp_near hh h).trans ?_
  have h₂ : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ (exp_pos (U-2*Z)).le) (exp_pos v).le
  refine h₃.trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith [S.large,S.error]

theorem close_power {p q l : ℕ} (hp : p ≤ D) (hq : q ≤ D) (hl : l ≤ L) :
    |R.r^(p*l)*R.s^(q*l) - exp (l*(R.a/m)*node m n p q)| ≤ exp (-Z-U) := by
  rw [← R.exp_power]
  apply S.near_calc
  · have h₁ : ((p*l:ℕ):ℝ) ≤ D*(L:ℝ) := by exact_mod_cast Nat.mul_le_mul hp hl
    have h₂ : ((q*l:ℕ):ℝ) ≤ D*(L:ℝ) := by exact_mod_cast Nat.mul_le_mul hq hl
    linarith [S.co.2,mul_le_mul_of_nonneg_left R.a_upper (Nat.cast_nonneg (α := ℝ) (p*l)),
      mul_le_mul_of_nonneg_left R.b_upper (Nat.cast_nonneg (α := ℝ) (q*l))]
  have hm : (1:ℝ) ≤ m := by exact_mod_cast S.hm
  have hm₀ : (m:ℝ) ≠ 0 := by linarith
  have e : ((p*l:ℕ):ℝ)*R.a + ((q*l:ℕ):ℝ)*R.b - l*(R.a/m)*node m n p q =
      -(((q*l:ℕ):ℝ)/m)*(n*R.a-m*R.b) := by
    unfold node
    push_cast
    field_simp
    ring
  have hql : ((q*l:ℕ):ℝ) ≤ D*(L:ℝ) := by exact_mod_cast Nat.mul_le_mul hq hl
  have hf : ((q*l:ℕ):ℝ)/m ≤ exp U := by
    refine (div_le_self (by positivity) hm).trans ?_
    linarith [S.co.2,add_one_le_exp U,show 0 ≤ (D:ℝ)*L by positivity]
  rw [e,abs_mul,abs_neg,abs_of_nonneg (by positivity),sub_eq_add_neg U,exp_add]
  exact mul_le_mul hf S.small (abs_nonneg _) (exp_pos _).le

end Scale

end CubicMin.Height
