import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

namespace Adjacent
noncomputable section

/-- Uniform control of the error remaining after removing the leading cubic. -/
def Stable (c : ℝ) (V : ℕ → ℝ) : Prop :=
  ∀ s S : ℕ, 1 ≤ s → 1 ≤ S →
    c * ((s:ℝ)^3 - (S:ℝ)^3) - (s + 11*(S:ℝ))*((s:ℝ)-S)^2 ≤ V s - V S

/-- These are the two dynamic programming inequalities, using the rounded
zero output for the upper bound and the actual successor for the lower bound. -/
structure Step (c : ℝ) (V W : ℕ → ℝ) : Prop where
  low : ∀ s : ℕ, 1 ≤ s → ∃ u : ℕ, 1 ≤ u ∧ u ≤ s ∧
       c*s^3 + W u - s*(u:ℝ) ≤ V s
  high : ∀ S u : ℕ, 1 ≤ u → u ≤ S →
       V S ≤ c*S^3 + 10*S + W u - S*(u:ℝ)

theorem stable_terminal (c : ℝ) : Stable c (fun s => c*s^3) := by
  intro s S hs hS
  dsimp
  linarith [show 0 ≤ ((s:ℝ)+11*S)*(s-S:ℝ)^2 by positivity]

theorem stable_increasing {c : ℝ} {V : ℕ → ℝ} (hc : 100 ≤ c) (hv : Stable c V)
    (s S : ℕ) (hs : 1 ≤ s) (h : s ≤ S) : V s ≤ V S := by
  have L := hv S s (hs.trans h) hs
  have a : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have b : (s:ℝ) ≤ S := by exact_mod_cast h
  have u : 0 ≤ (S:ℝ)-s := by linarith
  have q : 0 ≤ (S:ℝ)^2+S*s+s^2 := by positivity
  have k : ((S:ℝ)+11*s)*(S-s) ≤ 100*((S:ℝ)^2+S*s+s^2) := by
    nlinarith [show 0 ≤ (S:ℝ)*s by positivity]
  have e := k.trans (mul_le_mul_of_nonneg_right hc q)
  linarith [mul_le_mul_of_nonneg_right e u]

theorem stable_step {c d : ℝ} {V W : ℕ → ℝ} (hd : 100 ≤ d)
    (hw : Stable d W) (st : Step c V W) : Stable c V := by
  intro s S hs hS
  obtain ⟨u,hu,hus,lo⟩ := st.low s hs
  have hi := st.high S (min u S) (le_min hu hS) (min_le_right _ _)
  have dom := stable_increasing hd hw (min u S) u (le_min hu hS) (min_le_left _ _)
  have ux : (u:ℝ) ≤ s := by exact_mod_cast hus
  rcases lt_trichotomy s S with h | h | h
  · rw [min_eq_left (hus.trans h.le)] at hi
    have x : (s:ℝ)+1 ≤ S := by exact_mod_cast h
    have q : 1 ≤ ((s:ℝ)-S)^2 := by nlinarith
    have k := mul_le_mul_of_nonneg_left q (show 0 ≤ (s:ℝ)+11*S by positivity)
    linarith [mul_le_mul_of_nonneg_right x (Nat.cast_nonneg (α := ℝ) u),
      Nat.cast_nonneg (α := ℝ) s,Nat.cast_nonneg (α := ℝ) S,Nat.cast_nonneg (α := ℝ) u]
  · subst s; simp
  · have x : (S:ℝ)+1 ≤ s := by exact_mod_cast h
    have q : (s:ℝ)-S ≤ ((s:ℝ)-S)^2 := by nlinarith
    have k := mul_le_mul_of_nonneg_left q (show 0 ≤ (s:ℝ)+11*S by positivity)
    have w : (s:ℝ)*u-S*↑(min u S) ≤ (s+S:ℝ)*(s-S) := by
      rcases le_total u S with h'|h'
      · rw [min_eq_left h']
        nlinarith [mul_le_mul_of_nonneg_left ux (show 0 ≤ (s:ℝ)-S by linarith)]
      · rw [min_eq_right h']
        nlinarith
    linarith [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℝ) S)]

theorem scale_gap {V : ℕ → ℝ} {c t : ℝ} (hc : 100 ≤ c) (hv : Stable c V)
    (s S : ℕ) (hs : 1 ≤ s) (hS : 1 ≤ S)
    (l : 3*c*S^2 ≤ t) (r : t ≤ 3*c*S^2+S) :
    c*S*((s:ℝ)-S)^2 ≤ (V s-t*s)-(V S-t*S) := by
  have x : (t-3*c*S^2)*((s:ℝ)-S) ≤ S*((s:ℝ)-S)^2 := by
    rcases le_or_gt s S with h|h
    · have h' : (s:ℝ) ≤ S := by exact_mod_cast h
      exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans (by positivity)
    · have h' : (S:ℝ)+1 ≤ s := by exact_mod_cast h
      have z : (s:ℝ)-S ≤ ((s:ℝ)-S)^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) S),
        mul_le_mul_of_nonneg_right r (show 0 ≤ (s:ℝ)-S by linarith)]
  have a : 0 ≤ c*((s:ℝ)+S)-(s+12*S) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) s,Nat.cast_nonneg (α := ℝ) S]
  linarith only [x,hv s S hs hS,mul_nonneg a (sq_nonneg ((s:ℝ)-S))]

end
end Adjacent
