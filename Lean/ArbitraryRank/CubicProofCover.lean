import CubicProofRay
import CubicProofWindows

/-! Compile the full quantified direction cover, including every possible matrix in the verified enclosure. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {b t v u s : A → ℕ}

theorem Data.directions (q : Data D A) (hv : Knows A v) (hu : Knows A u)
    (hs : Knows A s) (hb : Knows A b) (ht : Knows A t) :
    Says D A (fun p => Directions (array D (q.m p) (q.m p) (q.a p)) (plane (q.m p) (v p))
      (plane (q.m p) (u p)) (readSystem D (q.m p) (s p)) (b p) (t p)) := by
  unfold Directions
  refine Says.both ((Expr.nat ht).pos.congr fun _ => Nat.cast_pos) ?_
  refine Says.allV q.axes ?_
  intro B j x hx _
  refine (memberProgram (j.known hv) hx).imp
    ((shortProgram (j.known hu) (j.known hb) hx).imp (((hx.box (j.known hb)).no).imp ?_))
  refine Says.allV (q.pull j).entries ?_
  intro C k Y hY _
  let l := j.thenDo k
  refine Says.allV (q.pull l).entries ?_
  intro E a Z hZ _
  let r := l.thenDo a
  let p := q.pull r
  have hx' := (hx.pull k).pull a
  have hy := Vector.apply (s := p.axes) (t := p.axes) (X := Z) hZ hx'
  exact (p.around (r.known ht) (hY.pull a) hZ).imp
    (rayProgram (r.known hv) (r.known hu) (r.known hs) (r.known hb) hx' hy)

#print axioms Data.directions
end CubicMin.Machine.Powers
