import CubicProofRow
import CubicProofDirections

/-! The gap tests use real variables for the image of the point, with no logarithm operation. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical
open PowerSystem


variable {A : Context} {D : Dialect} {m b r s : A → ℕ} {hm : Knows A m}
  {x v y : (p : A) → Space (Fin (m p))} {u : A → ℝ*}

theorem marginProgram (hb : Knows A b) :
    Expr D A (fun p => margin (b p)) :=
  ((Expr.nat hb).add Expr.one).inv

theorem squared (hx : Vector D (Shape.fin hm) x) :
    Expr D A (fun p => measure (x p)) := by
  unfold measure
  refine Expr.sum hm ?_
  intro B j i hi
  exact (hx j i hi).pow (Reads.const 2)

theorem rowGapProgram (hr : Knows A r) (hv : Vector D (Shape.fin hm) v)
    (hy : Vector D (Shape.fin hm) y) (hu : Expr D A u) :
    Says D A (fun p => (readRow D (m p) (r p)).Gap (v p) (y p) (u p)) := by
  unfold PowerRow.Gap
  refine Says.each (countKnown hr) ?_
  intro B j i hi
  have ha := exponentKnown (j.known hr) (i := i) hi
  have ht := linearProgram ha (hv.pull j)
  have hs := (linearProgram ha (hy.pull j)).sub (hu.pull j)
  refine Says.each (j.known (countKnown hr)) ?_
  intro C k l hl
  have hb := exponentKnown (k.known (j.known hr)) (i := l) hl
  exact ((linearProgram hb ((hv.pull j).pull k)).lt (ht.pull k)).imp
    ((linearProgram hb ((hy.pull j).pull k)).le (hs.pull k))

theorem gapProgram (hs : Knows A s) (hv : Vector D (Shape.fin hm) v)
    (hy : Vector D (Shape.fin hm) y) (hu : Expr D A u) :
    Says D A (fun p => (readSystem D (m p) (s p)).Gap (v p) (y p) (u p)) := by
  unfold PowerSystem.Gap
  refine Says.each (countKnown hs) ?_
  intro B j i hi
  exact rowGapProgram (rowAtKnown (j.known hs) (j := i) hi) (hv.pull j) (hy.pull j) (hu.pull j)

#print axioms squared
#print axioms rowGapProgram
#print axioms gapProgram
end CubicMin.Machine.Powers
