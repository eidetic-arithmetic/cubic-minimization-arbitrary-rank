import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightTrace
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Quantitative extrapolation of approximate zeros of an entire function at separated nodes. -/

set_option autoImplicit false
namespace CubicMin.Height
open Metric


private theorem account {R M δ : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M) (hd : 0 ≤ δ) (n : ℕ) :
    2*R*((1/2:ℝ)^n*((M+δ)/(8*R)) + (8*R)^n*(2*δ)) + δ ≤
       (1/2:ℝ)^(n+1)*M + (8*R)^(n+1)*δ := by
  have hR' : 0 < R := by linarith
  have e : 2*R*((1/2:ℝ)^n*((M+δ)/(8*R))) = (1/2:ℝ)^n*(M+δ)/4 := by
    field_simp
    ring
  have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := n)
  have h' : 1 ≤ R*(8*R)^n :=
    one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ (by linarith))
  rw [mul_add,e,pow_succ,pow_succ]
  linarith [mul_le_mul_of_nonneg_right h hd,
    mul_le_mul_of_nonneg_right h' hd,
    show 0 ≤ (1/2:ℝ)^n*M by positivity]

private theorem bound_dslope (f : ℂ → ℂ) (a z : ℂ) :
    ‖z-a‖*‖dslope f a z‖ ≤ ‖f z‖+‖f a‖ := by
  rw [← norm_smul,sub_smul_dslope]
  exact norm_sub_le _ _

/-- The scale of the main term is independent of the conditioning of the nodes. -/
theorem extrapolate {R M δ : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M) (hd : 0 ≤ δ)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hbig : ∀ z : ℂ, ‖z‖ = 16*R → ‖f z‖ ≤ M)
    (S : Finset ℂ) (hin : ∀ a ∈ S, ‖a‖ ≤ R) (htiny : ∀ a ∈ S, ‖f a‖ ≤ δ)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a-b‖) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖f z‖ ≤ (1/2:ℝ)^S.card*M + (8*R)^S.card*δ := by
  classical
  have hR' : 0 < R := by linarith
  induction S using Finset.induction_on generalizing M δ f with
  | empty =>
    simp only [Finset.card_empty,pow_zero,one_mul]
    refine le_trans ?_ (le_add_of_nonneg_right hd)
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0:ℂ)) (r := 16*R)) hf.diffContOnCl
    · intro w hw
      rw [frontier_ball _ (by positivity),mem_sphere,dist_zero_right] at hw
      exact hbig w hw
    · rw [closure_ball _ (by positivity),mem_closedBall,dist_zero_right]
      linarith
  | @insert a S ha ih =>
    have ha' := hin a (Finset.mem_insert_self _ _)
    have ha'' := htiny a (Finset.mem_insert_self _ _)
    let g := dslope f a
    have hg : Differentiable ℂ g := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (c := a) Filter.univ_mem).mpr hf.differentiableOn)
    have hbound (w : ℂ) (hw : ‖w‖ = 16*R) : ‖g w‖ ≤ (M+δ)/(8*R) := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      have hdist : 8*R ≤ ‖w-a‖ := by linarith [norm_sub_norm_le w a]
      apply le_trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg _))
      exact (bound_dslope f a w).trans (add_le_add (hbig w hw) ha'')
    have hnear (b : ℂ) (hb : b ∈ S) : ‖g b‖ ≤ 2*δ := by
      have i : b ∈ insert a S := Finset.mem_insert_of_mem hb
      have hdist := hsep b i a (Finset.mem_insert_self _ _)
        (by rintro rfl; exact ha hb)
      have h := mul_le_mul_of_nonneg_right hdist (norm_nonneg (dslope f a b))
      unfold g
      linarith [bound_dslope f a b,htiny b i]
    have hi := ih (by positivity) (by positivity) g hg hbound
      (fun b hb => hin _ (Finset.mem_insert_of_mem hb)) hnear
      (fun b hb c hc => hsep _ (Finset.mem_insert_of_mem hb) _ (Finset.mem_insert_of_mem hc))
    rw [Finset.card_insert_of_notMem ha]
    refine le_trans ?_ (account hR hM hd S.card)
    have hdist : ‖z-a‖ ≤ 2*R := by linarith [norm_sub_le z a]
    have h := mul_le_mul hdist hi (norm_nonneg _) (by positivity)
    unfold g at h
    rw [← norm_smul,sub_smul_dslope] at h
    linarith [norm_sub_norm_le (f z) (f a)]

end CubicMin.Height
