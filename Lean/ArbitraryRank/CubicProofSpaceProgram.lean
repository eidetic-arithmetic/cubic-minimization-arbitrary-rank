import CubicProofSpace

/-! Membership, inclusion and the positive real torus of a rational subspace are all uniform in the dimension and equation list. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {m v w : A → ℕ} {hm : Knows A m}
  {x : (p : A) → Space (Fin (m p))}

theorem countKnown (hv : Knows A v) : Knows A (fun p => count (v p)) := hv.first
theorem rowKnown (hv : Knows A v) {i : (p : A) → Fin (count (v p))} (hi : Idx i) :
    Knows A (fun p => atRow (v p) (i p)) := hv.second.field hi

theorem memberProgram (hv : Knows A v) (hx : Vector D (Shape.fin hm) x) :
    Says D A (fun p => x p ∈ plane (m p) (v p)) := by
  simp only [member]
  refine Says.each (countKnown hv) ?_
  intro B j i hi
  exact (linearProgram (rowKnown (j.known hv) (i := i) hi) (hx.pull j)).eq Expr.zero

theorem leProgram (hm : Knows A m) (hv : Knows A v) (hw : Knows A w) :
    Says D A (fun p => plane (m p) (v p) ≤ plane (m p) (w p)) := by
  simp only [standard_le (rational _ _)]
  refine Says.allV (Shape.fin hm) ?_
  intro B j y hy _
  exact (memberProgram (j.known hv) hy).imp (memberProgram (j.known hw) hy)

theorem partProgram (hv : Knows A v) (hx : Vector D (Shape.fin hm) x) (hs : ∀ p, StdV (x p)) :
    Says D A (fun p => PositivePart (plane (m p) (v p)) (x p)) := by
  have hp : Says D A (fun p => ∀ i, 0 < x p i) :=
    Says.each hm (fun j i hi => (hx j i hi).pos)
  have he : Says D A (fun p => ∀ i, mono (m p) (atRow (v p) i) (x p) = 1) := by
    refine Says.each (countKnown hv) ?_
    intro B j i hi
    exact (monoProgram (rowKnown (j.known hv) (i := i) hi) (hx.pull j)).eq Expr.one
  exact (hp.both he).congr fun p => (part (hs p)).symm

#print axioms memberProgram
#print axioms leProgram
#print axioms partProgram
end CubicMin.Machine.Powers
