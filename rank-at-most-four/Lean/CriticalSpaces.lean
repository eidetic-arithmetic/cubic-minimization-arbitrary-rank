import Mathlib

/-!
Auxiliary elementary identities for the manuscript. This file has not been
elaborated or checked by the Lean kernel in the producing environment.
It does not formalize the decision algorithms or the external theorems.
-/

namespace CriticalSpaces

noncomputable def quad (a b c x : ℝ) : ℝ := a*x^2 + b*x + c

theorem quadratic_symmetric_difference (a b c x v : ℝ) :
    quad a b c (x+v) + quad a b c (x-v) - 2*quad a b c x = 2*a*v^2 := by
  unfold quad
  ring

theorem negative_curvature_decreases_one_side (a b c x v : ℝ)
    (h : a*v^2 < 0) :
    quad a b c (x+v) < quad a b c x ∨
    quad a b c (x-v) < quad a b c x := by
  by_contra hn
  push_neg at hn
  have hdiff := quadratic_symmetric_difference a b c x v
  nlinarith [hn.1, hn.2]

theorem completed_square (a b x : ℝ) (ha : a ≠ 0) :
    a*x^2 + b*x = a*(x+b/(2*a))^2 - b^2/(4*a) := by
  field_simp
  ring

theorem cubic_translation (x a : ℝ) :
    (x+a)^3 = x^3+3*a*x^2+3*a^2*x+a^3 := by
  ring

end CriticalSpaces
