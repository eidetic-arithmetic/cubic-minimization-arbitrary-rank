import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightTwoBases

/-! The two-log bound in a form uniform in the second coefficient and in simultaneous translations. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real


def Weak (R : Roots) (C : ℝ) : Prop :=
  ∀ n k i l : ℕ, n ≠ i →
    exp (-(C*(log (2+|n*R.a-i*R.a|))^150)) ≤ |n*R.a-k*R.b-(i*R.a-l*R.b)|

private theorem allowance {x : ℝ} (hx : 0 ≤ x) :
    ∃ H : ℕ, 1000000 ≤ (H:ℝ) ∧ 21*(2+x) ≤ exp H ∧ (H:ℝ) ≤ 4000000*log (2+x) := by
  have hp : 0 < 2+x := by linarith
  have h₁ : 1/2 ≤ log (2+x) :=
    ln_two_lower.trans (log_le_log (by norm_num) (by linarith))
  have h₂ : 0 ≤ log (21*(2+x)) := log_nonneg (by linarith)
  let H := ⌈log (21*(2+x))⌉₊ + 1000000
  have e : (H:ℝ) = (⌈log (21*(2+x))⌉₊:ℝ)+1000000 := by unfold H; push_cast; rfl
  have h₃ := Nat.le_ceil (log (21*(2+x)))
  refine ⟨H,by linarith,?_,?_⟩
  · exact (log_le_iff_le_exp (by linarith : 0 < 21*(2+x))).mp (by linarith)
  · have hu : (H:ℝ) < log (21*(2+x)) + 1000001 :=
      by linarith [Nat.ceil_lt_add_one h₂]
    rw [log_mul (by norm_num) hp.ne'] at hu
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 21)]

theorem Roots.b_lower (R : Roots) : 1/10 ≤ R.b := by
  have hs : R.r ≤ R.s := R.rhi.trans R.slo
  exact R.a_lower.trans (log_le_log (by linarith [R.rlo]) hs)

noncomputable def cost : ℝ := 2*4000000^150

theorem cost_ge : 1 ≤ cost := by
  have h := one_le_pow₀ (show (1:ℝ) ≤ 4000000 by norm_num) (n := 150)
  unfold cost
  exact one_le_mul_of_one_le_of_one_le (by norm_num) h

private theorem weak_pos (R : Roots) (n k i l : ℕ) (h : i < n) :
    exp (-(cost*(log (2+|n*R.a-i*R.a|))^150)) ≤ |n*R.a-k*R.b-(i*R.a-l*R.b)| := by
  let x := n*R.a-i*R.a
  have hx₀ : (i:ℝ)+1 ≤ n := by exact_mod_cast (show i+1 ≤ n from h)
  have hx : 1/10 ≤ x := by
    unfold x
    linarith [R.a_lower,mul_le_mul_of_nonneg_right hx₀ R.a_pos.le]
  have hx' : 0 ≤ x := by linarith
  obtain ⟨H,hh,hb,hc⟩ := allowance hx'
  have hh' : 0 ≤ (H:ℝ) := by positivity
  have hcost : 2*(H:ℝ)^150 ≤ cost*(log (2+x))^150 := by
    unfold cost
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh' hc _) (by norm_num)
  change exp (-(cost*(log (2+|x|))^150)) ≤ _
  rw [abs_of_nonneg hx']
  apply le_trans (exp_le_exp.mpr (neg_le_neg hcost))
  by_cases hd : |n*R.a-k*R.b-(i*R.a-l*R.b)| < 1/10
  · obtain ⟨hd₁,hd₂⟩ := abs_lt.mp hd
    unfold x at hx hb
    have hl : l < k := by
      by_contra! he
      have hz : (k:ℝ)*R.b ≤ l*R.b := mul_le_mul_of_nonneg_right
        (by exact_mod_cast he) R.b_pos.le
      linarith
    have hle : ((k-l:ℕ):ℝ)+((n-i:ℕ):ℝ) ≤ exp H := by
      rw [Nat.cast_sub hl.le,Nat.cast_sub h.le]
      have h₁ := mul_le_mul_of_nonneg_left R.a_lower
        (sub_nonneg.mpr (show (i:ℝ) ≤ n by exact_mod_cast h.le))
      have h₂ := mul_le_mul_of_nonneg_left R.b_lower
        (sub_nonneg.mpr (show (l:ℝ) ≤ k by exact_mod_cast hl.le))
      linarith
    have e := two_bases R (Nat.sub_pos_of_lt hl) hh hle
    rw [Nat.cast_sub h.le,Nat.cast_sub hl.le] at e
    refine e.le.trans_eq ?_
    congr 1
    ring
  · apply le_trans _ (le_of_not_gt hd)
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h₁ := pow_le_pow_right₀ (show (1:ℝ) ≤ H by linarith) (show 1 ≤ 150 by decide)
    rw [pow_one] at h₁
    linarith [add_one_le_exp (2*(H:ℝ)^150)]

theorem weak (R : Roots) : Weak R cost := by
  intro n k i l hi
  rcases lt_or_gt_of_ne hi with h|h
  · rw [abs_sub_comm (n*R.a) (i*R.a), abs_sub_comm (n*R.a-k*R.b) _]
    exact weak_pos R i l n k h
  · exact weak_pos R n k i l h

end CubicMin.Height
