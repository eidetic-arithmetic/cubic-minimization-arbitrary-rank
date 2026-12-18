import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightEnlarge
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightDominant
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightRow

/-! An effective separation inequality for the two fixed logarithms, proved from the grid argument. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real


private theorem last_strip {H : ℕ} (hh : 1000000 ≤ (H:ℝ)) :
    H^40 + H^31 < H^45 := by
  have hn : 1000000 ≤ H := by exact_mod_cast hh
  have he : 1 ≤ H := by omega
  have h₁ := pow_le_pow_right₀ he (show 31 ≤ 40 by decide)
  have h₂ := pow_le_pow_right₀ he (show 1 ≤ 5 by decide)
  rw [pow_one] at h₂
  have h₃ := Nat.mul_lt_mul_of_pos_left (show 2 < H^5 by omega)
    (show 0 < H^40 by positivity)
  rw [show H^45 = H^40*H^5 by ring]
  omega

theorem two_bases (R : Roots) {m n H : ℕ} (hm : 0 < m) (hh : 1000000 ≤ (H:ℝ))
    (hb : (m:ℝ)+n ≤ exp H) :
    exp (-(2*(H:ℝ)^150)) < |n*R.a-m*R.b| := by
  by_contra! hsmall
  let P : Plan R H m n := ⟨hh,hm,hb,hsmall⟩
  obtain ⟨c,hc,hb',hz⟩ := P.enlarge
  obtain ⟨p,hp,hp',hw⟩ := row_exists c hc m (H^40) hm
  have h : 0 < H := P.hpos
  have he := hz p (hp'.trans_lt (last_strip hh)) 0 (by positivity)
  rw [value_row] at he
  have hr : (1:ℝ) ≤ R.r := by linarith [R.rlo]
  have hy : 1 ≤ R.r^p := one_le_pow₀ hr
  apply dominates _ hw hy _ he
  have hx : ((m*p:ℕ):ℝ) ≤ exp (50*H) := by
    have hu := P.nodes (le_refl (H^45))
    have h₁ : (m:ℝ)*p ≤ ((m:ℝ)+n)*((H^45:ℕ):ℝ) := by
      apply mul_le_mul (by simp) _ (by positivity) (by positivity)
      exact_mod_cast (hp'.trans (last_strip hh).le)
    rw [Nat.cast_mul]
    linarith [show 0 ≤ (m:ℝ)*p by positivity]
  apply (row_sum c (by positivity) hb' hx P.length).trans_lt
  rw [← exp_log (by linarith [R.rlo] : 0 < R.r),← exp_nat_mul,exp_lt_exp]
  push_cast
  have h₂ : (H:ℝ)^40 ≤ p := by exact_mod_cast hp
  change _ < p*R.a
  linarith [Budget.dominates hh,
    mul_le_mul_of_nonneg_left R.a_lower (Nat.cast_nonneg (α := ℝ) p)]

end CubicMin.Height
