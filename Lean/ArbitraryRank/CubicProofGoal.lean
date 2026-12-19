import CubicProofInitial
import CubicProofPages
import CubicProofRoute

/-! Read the original sign query without preprocessing it or computing any transcendental constants. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {m a l q z : A → ℕ} {hm : Knows A m}

theorem positiveProgram (D : Dialect) (hm : Knows A m) (ha : Knows A a) :
    Says D A (fun p => positiveBases D (m p) (a p)) := by
  unfold positiveBases
  refine Says.each hm ?_
  intro B j i hi
  refine Says.each (j.known hm) ?_
  intro C k t ht
  exact (arrayExpr (i := fun p => i (k p)) (t := t) (k.known (j.known ha)) (k.known hi) ht).pos

theorem goalProgram (hl : Knows A l) (hq : Knows A q)
    {x : (p : A) → Space (Fin (m p))} (hx : Vector D (Shape.fin hm) x) :
    Says D A (fun p => GoalSigns D (m p) (l p) (q p) (x p)) := by
  unfold GoalSigns
  refine Says.each hl ?_
  intro B j i hi
  refine Expr.pos (Expr.sum (j.known hm) ?_)
  intro C k t ht
  exact (arrayExpr (i := fun p => i (k p)) (t := t) (k.known (j.known hq)) (k.known hi) ht).mul
    ((hx.pull j) k t ht)

theorem rootProgram (D : Dialect) (hm : Knows A m) (hl : Knows A l)
    (hq : Knows A q) (hz : Knows A z) :
    Says D A (fun p => Routes D (pages (z p)) 0 (GoalSigns D (m p) (l p) (q p))) := by
  unfold Routes
  refine Says.allV (Shape.fin hm) ?_
  intro B j y hy hs
  exact (partProgram (Reads.const 0) hy hs).imp
    ((goalProgram (j.known hl) (j.known hq) hy).imp
      (citesProgram (j.known hz) (Reads.const 0) hy))

#print axioms positiveProgram
#print axioms goalProgram
#print axioms rootProgram
end CubicMin.Machine.Powers
