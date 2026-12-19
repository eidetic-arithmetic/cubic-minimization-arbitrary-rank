import CubicQDialect
import CubicComputeRational

/-! On the explicit numbering by a rational polynomial and a rational
interval, the unboundedness problem is computable in all dimensions.
The optimizer takes just two effective arithmetic inputs. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open QE (canonical)

theorem escape_decidable : ComputablePred unbounded := unbounded_computable canonical

theorem escape_spec :
    ∃ f : ℕ → Bool, Computable f ∧ ∀ {n : ℕ} (p : Input n),
      f (packInput p) = true ↔ p.escapes := unbounded_spec canonical

variable (U : Powers.Refutations canonical) (F : Frames.Effective canonical)

include U F in
theorem minimize :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ {n : ℕ} (q : Input n),
      q.correct (readVerdict n (f (packInput q))) := optimizer_spec U F

include U F in
theorem decideBelow :
    ∃ f : ℕ → Bool, Computable f ∧ ∀ {n : ℕ} (q : Input n) (t : ℚ),
      f (packBelow q t) = true ↔ ∃ x, q.feasible x ∧ q.value x ≤ t := below_spec U F

#print axioms escape_decidable
#print axioms escape_spec
#print axioms minimize
#print axioms decideBelow
end CubicMin.Machine
