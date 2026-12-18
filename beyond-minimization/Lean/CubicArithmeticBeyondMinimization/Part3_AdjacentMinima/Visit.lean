import CubicArithmeticBeyondMinimization.Part3_AdjacentMinima.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Adjacent
noncomputable section
set_option maxHeartbeats 800000

/-- Compare the cost of a head with output x and prescribed successor S
with an arbitrary head y and successor s. The three assumptions on Δ are
the coarse, strict and same-output estimates for the head energy difference. -/
theorem force_head {x y s S : ℕ} {Δ c : ℝ}
    (hc : 100 ≤ c) (hS : 4*((x:ℝ)^2+4) ≤ S) (hs : 1 ≤ s)
    (loose : -(S:ℝ) ≤ Δ)
    (strict : y ≠ x → (y:ℝ)^2 < 2*((x:ℝ)^2+2) → S*((x:ℝ)^2+2) ≤ Δ)
    (same : y = x → 0 ≤ Δ) (h : y ≠ x ∨ s ≠ S) :
    S*(x:ℝ)^2 + S ≤ Δ + s*(y:ℝ)^2 + c*S*((s:ℝ)-S)^2 := by
  have sp : 0 ≤ (S:ℝ) := by positivity
  have sup : 0 ≤ (s:ℝ) := by positivity
  have cp : 0 ≤ c := by linarith
  have e : 0 ≤ c*S*((s:ℝ)-S)^2 := by positivity
  have g : 0 ≤ s*(y:ℝ)^2 := by positivity
  by_cases eq : y = x
  · have ne := h.resolve_left (not_not.mpr eq)
    have paid := same eq
    subst y
    have j : (S:ℝ)-s ≤ ((s:ℝ)-S)^2 ∧ 1 ≤ ((s:ℝ)-S)^2 := by
      rcases lt_or_gt_of_ne ne with h|h
      · have k : (s:ℝ)+1 ≤ S := by exact_mod_cast h
        constructor <;> nlinarith
      · have k : (S:ℝ)+1 ≤ s := by exact_mod_cast h
        constructor <;> nlinarith
    have k : (x:ℝ)^2+S ≤ c*S := by nlinarith
    linarith only [paid, mul_le_mul_of_nonneg_right j.1 (sq_nonneg (x:ℝ)),
      mul_le_mul_of_nonneg_left j.2 sp,
      mul_le_mul_of_nonneg_right k (sq_nonneg ((s:ℝ)-S))]
  by_cases small : (y:ℝ)^2 < 2*((x:ℝ)^2+2)
  · linarith [strict eq small]
  rcases le_total (S:ℝ) (2*s) with h1|h1
  · have r := mul_le_mul_of_nonneg_left (le_of_not_gt small) sup
    linarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (x:ℝ)^2+2 by positivity)]
  · have q : (x:ℝ)^2+2 ≤ ((s:ℝ)-S)^2 := by
      nlinarith [sq_nonneg (x:ℝ)]
    have j : (S:ℝ) ≤ c*S := by nlinarith
    linarith [mul_le_mul_of_nonneg_left q sp,
      mul_le_mul_of_nonneg_right j (sq_nonneg ((s:ℝ)-S))]

/-- One induction step of the visit lemma, including competitors whose
suffix outputs differ even when the first block and next scale agree.
The child gap is required only on the selected slice S. -/
theorem extend_gap {x y s S : ℕ} {V : ℕ → ℝ} {t c g A B U : ℝ}
    (hc : 100 ≤ c) (hv : Stable c V)
    (hS : 4*((x:ℝ)^2+4) ≤ S) (hs : 1 ≤ s)
    (l : 3*c*S^2 ≤ t) (r : t ≤ 3*c*S^2+S)
    (loose : -(S:ℝ) ≤ B-A)
    (strict : y ≠ x → (y:ℝ)^2 < 2*((x:ℝ)^2+2) → S*((x:ℝ)^2+2) ≤ B-A)
    (same : y = x → 0 ≤ B-A)
    (budget : g ≤ S)
    (tail_min : V s ≤ U)
    (changed : y = x → s = S → V S + g ≤ U) :
    A + S*(x:ℝ)^2 - t*S + V S + g ≤ B + s*(y:ℝ)^2 - t*s + U := by
  by_cases h : y ≠ x ∨ s ≠ S
  · have h1 : (1:ℝ) ≤ S := by nlinarith [sq_nonneg (x:ℝ)]
    have h2 : 1 ≤ S := by exact_mod_cast h1
    linarith only [force_head hc hS hs loose strict same h,
      scale_gap hc hv s S hs h2 l r,budget,tail_min]
  push Not at h
  obtain ⟨rfl,rfl⟩ := h
  linarith only [same rfl,changed rfl rfl]

end
end Adjacent
