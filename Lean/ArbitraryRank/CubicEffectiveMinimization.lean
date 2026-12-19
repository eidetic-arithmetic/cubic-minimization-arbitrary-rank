import CubicComputability
import CubicProofRefutations

/-!
One uniform Turing machine for every dimension. The two quantitative
arithmetic hypotheses refer to short frames and one exponential sum.
Real logarithm independence is used only as a mathematical implication.
There is no algorithmic input for any decision problem.
-/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open QE (canonical)

variable (F : Frames.Effective canonical) (U : Powers.EffectiveUnits canonical)
  (S : RealLogIndependence)

include F U S in
theorem effective_minimize :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ {n : ℕ} (q : Input n),
      q.correct (readVerdict n (f (packInput q))) :=
  minimize (U.refutations S) F

include F U S in
theorem effective_below :
    ∃ f : ℕ → Bool, Computable f ∧ ∀ {n : ℕ} (q : Input n) (t : ℚ),
      f (packBelow q t) = true ↔ ∃ x, q.feasible x ∧ q.value x ≤ t :=
  decideBelow (U.refutations S) F

#print axioms effective_minimize
#print axioms effective_below
end CubicMin.Machine
