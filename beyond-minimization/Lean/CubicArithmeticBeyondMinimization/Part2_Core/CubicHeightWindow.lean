import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightFit

/-! A two-step integer window forces the difference of the logarithms to be small at the preceding scale. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real


private theorem signed_log {a b x w : ℝ} (hx : 0 < x) (hw : 0 ≤ w)
    (hb : x ≤ 2*exp b) (hs : exp a-exp b ≤ 2*w) :
    (a-b)*x ≤ 4*w := by
  rcases le_total a b with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hx.le).trans (by positivity)
  have he := add_one_le_exp (a-b)
  rw [exp_sub,le_div_iff₀ (exp_pos b)] at he
  linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h)]

theorem window {a b x y z w : ℝ} (hw : 16 ≤ w) (hz : w ≤ z) (hx : 8*z ≤ x)
    (hu : |x-exp a| ≤ 2) (hv : |y-exp b| ≤ 2) (he : |x-y| ≤ w) :
    |a-b| *x ≤ 4*w := by
  rw [← abs_of_pos (show 0 < x by linarith),← abs_mul,abs_le]
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  constructor
  · have := signed_log (a := b) (b := a) (x := x) (w := w)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · exact signed_log (by linarith) (by linarith) (by linarith) (by linarith)

/-- A difference across two successive comparisons removes their common large scale. -/
theorem compare_gap {a b p x z d : ℝ} (hz : 16 ≤ z) (hx : 8*z ≤ x)
    (ha : |x-exp a| ≤ 2) (hp : |z-exp p| ≤ 2)
    (hb : |a-b| *x ≤ 4*z) (hd : |d| *x ≤ 4*z) :
    p < a ∧ |a-b-d| *exp (a-p) ≤ 32 := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  have hxx : 0 ≤ x := by linarith
  have h : |a-b-d| *x ≤ 8*z := by
    have he := mul_le_mul_of_nonneg_right (abs_sub (a-b) d) hxx
    linarith
  refine ⟨exp_lt_exp.mp (by linarith), ?_⟩
  rw [exp_sub,← mul_div_assoc,div_le_iff₀ (exp_pos p)]
  have hax : exp a ≤ 2*x := by linarith
  linarith [mul_le_mul_of_nonneg_left hax (abs_nonneg (a-b-d))]

noncomputable def tower : ℕ → ℝ → ℝ
  | 0, t => t
  | m+1, t => exp (tower m t)

theorem start_le (m : ℕ) (t : ℝ) : t ≤ tower m t := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [tower]
    linarith [add_one_le_exp (tower m t)]

set_option maxRecDepth 4096 in
theorem amplify {C K t g D δ : ℝ} (hc : 1 ≤ C) (hk : C*151^150+64 ≤ K)
    (ht : K+2 ≤ t) (hg : K*t^150 ≤ g) (hD : 0 ≤ D) (hu : δ*exp g ≤ 32)
    (hl : exp (-(C*(log (2+D))^150)) ≤ δ) :
    K*(exp t)^150 ≤ D := by
  have h := (mul_le_mul_of_nonneg_right hl (exp_pos g).le).trans hu
  rw [← exp_add] at h
  have hl' := add_one_le_exp (-(C*(log (2+D))^150)+g)
  have hc' : 0 ≤ C := by linarith
  have hk' : 0 < K := by linarith [show 0 ≤ C*151^150 by positivity]
  have hp : 1 ≤ t := by linarith only [ht,hk']
  have het : 1 ≤ exp t := one_le_exp_iff.mpr (by linarith only [hp])
  by_contra! he
  have hw : 2+D < (K+2)*(exp t)^150 := by
    linarith only [he,one_le_pow₀ het (n := 150)]
  have hw' := log_lt_log (show 0 < 2+D by linarith only [hD]) hw
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp] at hw'
  have hw'' : log (2+D) ≤ 151*t := by
    push_cast at hw'
    linarith only [hw',ht,log_le_sub_one_of_pos (show 0 < K+2 by positivity)]
  have hl₀ : 0 ≤ log (2+D) := log_nonneg (by linarith only [hD])
  have hpow := pow_le_pow_left₀ hl₀ hw'' 150
  rw [mul_pow] at hpow
  have hlast := mul_le_mul_of_nonneg_left hpow hc'
  linarith only [h,hl',hg,hlast,mul_le_mul_of_nonneg_right hk (show 0 ≤ t^150 by positivity),
    one_le_pow₀ hp (n := 150)]

end CubicMin.Height
