import Squares.SolveGraph

/-! Computations use independent coordinates, with no supplied pencil. -/
namespace Squares.One.Search.Examples
open Curve Cost Cubic

def parabola := var * var
def height : Input (Fin 0) := monom 1 [.t] (by decide)
def price : Input (Fin 1) := monom 1 [.t] (by decide) + monom 1 [.free 0,.free 0] (by decide)
def falling : Input (Fin 0) := monom (-1) [.t] (by decide)
def pure : Input (Fin 1) := monom 1 [.free 0,.free 0,.free 0] (by decide)

#guard @decide _ ((price.graph parabola).threshold 0)
#guard !@decide _ ((price.graph parabola).threshold (-1))
#guard @decide _ ((price.graph parabola).coercive)
#guard !@decide _ (((const 0 : Input (Fin 0)).graph parabola).coercive)
#guard ((price.graph parabola).minimum (graph_mem _ _)).map
  (fun (m,z) => (m,z .x,z .t,z (.free 0))) == some (0,0,0,0)
#guard match (falling.graph parabola).result (graph_mem _ _) with
  | .minimum .. => false
  | .unbounded v _ => v .x 13 == 13 && v .t 13 == 169
#guard @decide _ ((pure.graph parabola).below)
#guard @decide _ ((height.graph (var * var * var)).threshold (-1))

end Squares.One.Search.Examples
