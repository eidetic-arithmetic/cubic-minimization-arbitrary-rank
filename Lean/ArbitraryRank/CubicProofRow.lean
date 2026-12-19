import CubicProofCodes
import CubicProofSpaceProgram

/-! Compile evaluation and leading groups directly from the same finite coefficient and exponent lists. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {m s r : A → ℕ} {hm : Knows A m}
  {x v : (p : A) → Space (Fin (m p))}

theorem rowAtKnown (hs : Knows A s) {j : (p : A) → Fin (count (s p))} (hj : Idx j) :
    Knows A (fun p => rowAt (s p) (j p)) := (rowKnown hs (i := j) hj).first

theorem strictProgram (hs : Knows A s) {j : (p : A) → Fin (count (s p))} (hj : Idx j) :
    Says D A (fun p => strictAt (s p) (j p) = true) :=
  Says.read ((rowKnown hs (i := j) hj).second.testEq (Reads.const 1))

theorem exponentKnown (hr : Knows A r) {i : (p : A) → Fin (count (r p))} (hi : Idx i) :
    Knows A (fun p => exponent (r p) (i p)) := (rowKnown hr (i := i) hi).second

theorem coeffProgram (hr : Knows A r) {i : (p : A) → Fin (count (r p))} (hi : Idx i) :
    Expr D A (fun p => D.coeff (coefficient (r p) (i p))) :=
  Expr.lit (rowKnown hr (i := i) hi).first

theorem rowProgram (hr : Knows A r) (hx : Vector D (Shape.fin hm) x) :
    Expr D A (fun p => (readRow D (m p) (r p)).laurent (x p)) := by
  refine Expr.sum (countKnown hr) ?_
  intro B j i hi
  have hc := coeffProgram (D := D) (j.known hr) (i := i) hi
  have hL := monoProgram (exponentKnown (j.known hr) (i := i) hi) (hx.pull j)
  refine (hc.mul hL).congr fun p => ?_
  exact congrArg (D.coeff (coefficient (r (j p)) (i p)) * ·)
    (monomial (exponent (r (j p)) (i p)) (x (j p)) (linear_int _ _)).symm

theorem highProgram (D : Dialect) (hr : Knows A r) (hv : Vector D (Shape.fin hm) v)
    {i : (p : A) → Fin (count (r p))} (hi : Idx i) :
    Says D A (fun p => i p ∈ (readRow D (m p) (r p)).highest (v p)) := by
  refine Says.congr ?_ (fun p => ((readRow D (m p) (r p)).highest_iff (v := v p) (i := i p)).symm)
  have ht := linearProgram (exponentKnown hr (i := i) hi) hv
  refine Says.each (countKnown hr) ?_
  intro B j k hk
  exact (linearProgram (exponentKnown (j.known hr) (i := k) hk) (hv.pull j)).le (ht.pull j)

#print axioms rowProgram
#print axioms highProgram
end CubicMin.Machine.Powers
