import CubicProofInput
import CubicProofDirections

/-! Compile the algebraic window on a logarithm matrix at a variable root order. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {t : A → ℕ} {x y z : A → ℝ*}

theorem intervalProgram (ht : Knows A t) (hx : Expr D A x)
    (hy : Expr D A y) (hz : Expr D A z) :
    Says D A (fun p => Interval (t p) (x p) (y p) (z p)) := by
  have hn := Expr.nat (D := D) ht
  exact hy.pos.both (((hy.pow ht).eq hx).both
    (((hn.mul (hy.inv.sub Expr.one)).neg.le hz).both (hz.le (hn.mul (hy.sub Expr.one)))))

theorem Data.around (q : Data D A) (ht : Knows A t)
    {Y Z : (p : A) → Entries (Fin (q.m p)) (Fin (q.m p))}
    (hy : Vector D q.entries Y) (hz : Vector D q.entries Z) :
    Says D A (fun p => Around (t p) (array D (q.m p) (q.m p) (q.a p)) (Y p) (Z p)) := by
  unfold Around
  refine q.entries.all ?_
  intro B j i hi
  have hc : ((q.axes.atP j).prod (q.axes.atP j)).Slot i := hi
  have hx := arrayExpr (D := D) (i := fun p => (i p).1) (t := fun p => (i p).2)
    (j.known q.ha) hc.left hc.right
  exact intervalProgram (j.known ht) hx (hy j i hi) (hz j i hi)

#print axioms intervalProgram
#print axioms Data.around
end CubicMin.Machine.Powers
