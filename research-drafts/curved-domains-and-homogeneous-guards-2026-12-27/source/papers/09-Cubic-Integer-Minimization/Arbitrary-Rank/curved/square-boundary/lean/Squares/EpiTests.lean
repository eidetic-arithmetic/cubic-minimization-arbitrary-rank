import Squares.SolveEpi
import Squares.GraphTests

/-! Evaluations on the full epigraph. The last example admits no
constant integer height shift valid on a whole tail. -/
namespace Squares.One.Search.Examples
open Curve Cost Cubic

def epi {n : ℕ} (f : Input (Fin n)) := f.oneSquare 1 0 0 (by decide) false
def rescale : Input (Fin 1) :=
  monom 2 [.t,.t,.t] (by decide) + monom 1 [.free 0,.free 0] (by decide) -
  monom 2 [.x,.t,.free 0] (by decide)

#guard !@decide _ ((epi height).threshold (-1))
#guard @decide _ ((epi height).coercive)
#guard !@decide _ ((epi (const 0 : Input (Fin 0))).coercive)
#guard match (epi falling).result (model_mem _ _ _ _ _) with
  | .minimum .. => false
  | .unbounded v _ => v .t 19 > 0 && v .x 19 == 0
#guard ((epi price).minimum (model_mem _ _ _ _ _)).map
  (fun (m,z) => (m,z .x,z .t,z (.free 0))) == some (0,0,0,0)
#guard @decide _ ((epi price).coercive)
#guard !@decide _ ((epi rescale).threshold (-1))

end Squares.One.Search.Examples
