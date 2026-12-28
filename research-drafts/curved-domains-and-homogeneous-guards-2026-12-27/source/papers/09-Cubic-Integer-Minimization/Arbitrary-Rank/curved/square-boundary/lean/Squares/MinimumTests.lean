import Squares.Minimum
import Squares.ThresholdTests

/-! Exercise the actual witnesses as well as the two-way decision. -/
namespace Squares.One.Search.Tests
open Curve

#guard square.minimum.map (fun (m,x,z) => (m,x,z 0)) == some (4,2,2)
#guard singular.minimum.map (fun (m,x,z) => (m,x,z 0,z 1)) == some (8,0,0,0)

def freefall : Family (Fin 1) := ⟨fun _ _ => k 1,fun _ => k 0,-var,fun _ _ _ => rfl⟩
#guard match freefall.result with
  | .minimum .. => false
  | .unbounded a s v _ => a == 0 && s == 1 && v 0 15 == 0

end Squares.One.Search.Tests
