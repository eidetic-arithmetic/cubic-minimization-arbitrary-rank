import CubicProofPairs
import CubicProofClean

/-! Checking the assumptions on the coefficient supports and the two rational subspaces of a sign system. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {m v u r s : A → ℕ}

theorem separateProgram (D : Dialect) (hm : Knows A m) (hv : Knows A v) (hr : Knows A r) :
    Says D A (fun p => (readRow D (m p) (r p)).Separated (plane (m p) (v p))) := by
  refine Says.congr ?_ fun p => (separated_std _ (rational _ _)).symm
  refine eachPair hr ?_
  intro B j i k hi hk
  have hi' := exponentKnown (j.known hr) (i := i) hi
  have hk' := exponentKnown (j.known hr) (i := k) hk
  refine Says.exV (Shape.fin (j.known hm)) ?_
  intro C t x hx _
  exact (memberProgram (t.known (j.known hv)) hx).both
    ((linearProgram (t.known hi') hx).ne (linearProgram (t.known hk') hx))

theorem avoidProgram (D : Dialect) (hm : Knows A m) (hu : Knows A u) (hr : Knows A r) :
    Says D A (fun p => (readRow D (m p) (r p)).Avoids (plane (m p) (u p))) := by
  refine Says.congr ?_ fun p => (avoids_std _ (rational _ _)).symm
  refine Says.each (countKnown hr) ?_
  intro B j i hi
  have hi' := exponentKnown (j.known hr) (i := i) hi
  refine Says.allV (Shape.fin (j.known hm)) ?_
  intro C t x hx _
  exact (memberProgram (t.known (j.known hu)) hx).imp ((linearProgram (t.known hi') hx).eq Expr.zero)

theorem neatProgram (D : Dialect) (hm : Knows A m) (hv : Knows A v) (hu : Knows A u)
    (hs : Knows A s) :
    Says D A (fun p => Neat (plane (m p) (v p)) (plane (m p) (u p)) (readSystem D (m p) (s p))) := by
  unfold Neat
  refine Says.each (countKnown hs) ?_
  intro B j i hi
  have hr := rowAtKnown (j.known hs) (j := i) hi
  exact (fullProgram D hr _).both ((nonzeroProgram D hr _).both
    ((separateProgram D (j.known hm) (j.known hv) hr).both
      (avoidProgram D (j.known hm) (j.known hu) hr)))

#print axioms separateProgram
#print axioms avoidProgram
#print axioms neatProgram
end CubicMin.Machine.Powers
