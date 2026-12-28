import Squares.Proper
import Squares.MinimumTests
/-! A growing minimum, a singular fibre, descent and a flat family. -/
namespace Squares.One.Search.Tests
open Curve
def flat : Family (Fin 1) := ⟨fun _ _ => k 1,fun _ => k 0,k 0,fun _ _ _ => rfl⟩
#guard @decide _ square.coercive
#guard !(@decide _ singular.coercive)
#guard !(@decide _ freefall.coercive)
#guard !(@decide _ flat.coercive)
end Squares.One.Search.Tests
