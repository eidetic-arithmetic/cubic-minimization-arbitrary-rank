import CubicExplicitFrames
import CubicExplicitUnits
import CubicEffectiveMinimization

/-! Unrestricted cubic integer minimization from two mathematical propositions. No computability or oracle hypotheses. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine
open Machine.QE (canonical)


variable (A : EffectiveSubspace.Statement) (S : RealLogIndependence)

include A S in
theorem minimize :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ {n : ℕ} (q : Input n),
      q.correct (readVerdict n (f (packInput q))) := by
  obtain ⟨F⟩ := effective_frames A canonical
  obtain ⟨U⟩ := effective_units A canonical
  exact Machine.effective_minimize F U S

include A S in
theorem below :
    ∃ f : ℕ → Bool, Computable f ∧ ∀ {n : ℕ} (q : Input n) (t : ℚ),
      f (packBelow q t) = true ↔ ∃ x, q.feasible x ∧ q.value x ≤ t := by
  obtain ⟨F⟩ := effective_frames A canonical
  obtain ⟨U⟩ := effective_units A canonical
  exact Machine.effective_below F U S

#print axioms minimize
#print axioms below
end CubicMin.Explicit
