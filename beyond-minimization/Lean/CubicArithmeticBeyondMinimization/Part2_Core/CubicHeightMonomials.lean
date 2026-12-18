import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightGrid

/-! Bounds for each monomial on a finite integer rectangle. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real


theorem ln_two_upper : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem ln_two_lower : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at h
  linarith

theorem pow_exp {x X : ℝ} (hx : 0 ≤ x) (hl : x ≤ exp X) (k : ℕ) :
    x^k ≤ exp (k*X) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ hx hl k

theorem two_power_exp (k : ℕ) : (2:ℝ)^k ≤ exp k := by
  simpa only [mul_one] using pow_exp (by norm_num : (0:ℝ) ≤ 2)
    (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) k

theorem tensor_exp {D : ℕ} {p q : ℕ} (hp : p ≤ D) (hq : q ≤ D)
    (i : Nine) : |(tensor p q i:ℝ)| ≤ exp (2*(D:ℝ)) := by
  have h : |(tensor p q i:ℝ)| ≤ 2^(p+q) := by exact_mod_cast tensor_bound p q i
  apply (h.trans (two_power_exp _)).trans
  exact exp_le_exp.mpr (by exact_mod_cast (show p+q ≤ 2*D by omega))

theorem node_upper (m n : ℕ) {D p q : ℕ} (hp : p ≤ D) (hq : q ≤ D) :
    (node m n p q:ℝ) ≤ ((m:ℝ)+n)*D := by
  have h : node m n p q ≤ (m+n)*D := by
    rw [node,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)
  exact_mod_cast h

theorem entry_size {m n D K L p q : ℕ} (hp : p ≤ D) (hq : q ≤ D)
    {X : ℝ} (hx : 0 ≤ X) (hr : ((m:ℝ)+n)*D ≤ exp X) (i : Nine) (j : Cell K L) :
    |(entry m n p q i j:ℝ)| ≤ exp (K*X+2*(D:ℝ)*L) := by
  have h1 := pow_exp (by positivity : (0:ℝ) ≤ node m n p q)
    ((node_upper m n hp hq).trans hr) j.1.val
  have h2 := tensor_exp (Nat.mul_le_mul hp j.2.isLt.le)
    (Nat.mul_le_mul hq j.2.isLt.le) i
  rw [Nat.cast_mul,← mul_assoc] at h2
  have hj : (j.1.val:ℝ) ≤ K := by exact_mod_cast j.1.isLt.le
  rw [entry,Int.cast_mul,abs_mul,Int.cast_pow,Int.cast_natCast,
    abs_of_nonneg (by positivity),exp_add]
  exact mul_le_mul (h1.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj hx)))
    h2 (abs_nonneg _) (exp_pos _).le

theorem Roots.a_upper (R : Roots) : R.a ≤ 1 := by
  unfold a
  linarith [log_le_sub_one_of_pos (show 0 < R.r by linarith [R.rlo]),R.rhi]

theorem Roots.b_upper (R : Roots) : R.b ≤ 1 := by
  unfold b
  linarith [log_le_sub_one_of_pos (show 0 < R.s by linarith [R.slo]),R.shi]

theorem Roots.a_lower (R : Roots) : 1/10 ≤ R.a := by
  have hpos : 0 < R.r := by linarith [R.rlo]
  have h := log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [log_inv] at h
  have hi : R.r⁻¹ ≤ 9/10 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith [R.rlo]
  unfold a
  linarith

theorem Roots.exp_power (R : Roots) (p q : ℕ) :
    exp (p*R.a+q*R.b) = R.r^p*R.s^q := by
  rw [exp_add,exp_nat_mul,exp_nat_mul,a,b,
    exp_log (by linarith [R.rlo] : 0 < R.r),exp_log (by linarith [R.slo] : 0 < R.s)]

end CubicMin.Height
