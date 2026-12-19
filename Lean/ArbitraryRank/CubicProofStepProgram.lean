import CubicProofRowChecks
import CubicProofCover
import CubicProofNeat

/-! Compile the entire negative proof predicate as a real-closed-field program, conditional only on effective single-row estimates. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {v u s b t c r z : A → ℕ}

theorem Data.emptyBox (q : Data D A) (hv : Knows A v) (hc : Knows A c) (hs : Knows A s) :
    Says D A (fun p => EmptyBox (q.M p) (v p) (c p) (readSystem D (q.m p) (s p))) := by
  unfold EmptyBox
  refine Says.allZ q.axes hc ?_
  intro B j x hx hz hb
  have hy := (q.pull j).evaluate hx (j.known hc) hz hb
  refine (memberProgram (j.known hv) hx).imp ?_
  exact ((polynomialProgram (j.known hs) hy).congr fun _ => PowerSystem.polynomial_exp _ _).no

namespace EffectiveUnits
variable (U : EffectiveUnits D)

theorem stepProgram (q : Data D A) (hz : Knows A z) (hr : Knows A r)
    (hv : Knows A v) (hu : Knows A u) (hs : Knows A s) (hb : Knows A b)
    (ht : Knows A t) (hc : Knows A c) :
    Says D A (fun p => U.Step (q.M p) (q.a p) (prior (pages (z p)) (r p))
      (v p) (u p) (s p) (b p) (t p) (c p)) :=
  (q.valid hv hu hc).both ((neatProgram D q.hm hv hu hs).both ((leKnown hb hc).both
    ((q.directions hv hu hs hb ht).both ((q.emptyBox hv hc hs).both
      ((U.rowsProgram q hz hr hv hs hb hc).both (topsProgram D q.hm hz hr hv hu hb hs))))))

theorem bookProgram (q : Data D A) (hz : Knows A z) :
    Says D A (fun p => Verified (U.rule (q.M p) (q.a p)) (pages (z p))) := by
  refine verifiedProgram hz ?_
  intro B j x hx
  exact U.stepProgram (q.pull j) (j.known hz) hx (slotKnown hx 0) (slotKnown hx 1)
    (slotKnown hx 2) (slotKnown hx 3) (slotKnown hx 4) (slotKnown hx 5)

end EffectiveUnits

#print axioms Data.emptyBox
#print axioms EffectiveUnits.stepProgram
#print axioms EffectiveUnits.bookProgram
end CubicMin.Machine.Powers
