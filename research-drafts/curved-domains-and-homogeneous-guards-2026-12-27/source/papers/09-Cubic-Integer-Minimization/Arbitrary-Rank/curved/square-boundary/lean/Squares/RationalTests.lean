import Squares.RationalSolve
import Squares.GraphTests

/-! Rounding, negative abscissas and missing equality classes. -/
namespace Squares.One.Search.Examples
open Cost Curve

#guard (quadratic 1 1 (-1)).ceiling 1 2 (by decide) (-2) == 3
#guard match height.solveSquare 2 0 1 2 (by decide) (by decide) true with
  | .empty _ => true
  | _ => false

#guard match height.solveSquare 1 0 1 2 (by decide) (by decide) true with
  | .answer (.minimum m z _ _ _) => m == 1 && z .t == 1 && (z .x)^2 == 1
  | _ => false

#guard match height.solveSquare 1 1 (-1) 2 (by decide) (by decide) false with
  | .answer (.minimum m z _ _ _) => m == 0 && z .t == 0 && z .x * (z .x+1) == 0
  | _ => false

#guard @decide _ ((falling.rationalQuadratic 1 0 0 2 (by decide) (by decide) false).below)
#guard !@decide _ (inhabited (Fin 1) true (var * var * var + k 2) 7 (by decide))

end Squares.One.Search.Examples
