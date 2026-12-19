import CubicProofSendProgram
import CubicProofStep
import CubicProofPairs

/-! Compile every exceptional value and every distinct pair of terms using the single-row arithmetic table. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {z r v s c b l g : A → ℕ}

theorem casesProgram (q : Data D A) (hz : Knows A z) (hr : Knows A r)
    (hv : Knows A v) (hc : Knows A c) (hs : Knows A s) (hl : Knows A l) (hg : Knows A g) :
    Says D A (fun p => Cases D (q.M p) (prior (pages (z p)) (r p)) (v p) (c p)
      (readSystem D (q.m p) (s p)) (readRow D (q.m p) (l p)) (g p)) := by
  unfold Cases
  refine eachPair hl ?_
  intro B j i k hi hk
  have ha := exponentKnown (j.known hl) (i := i) hi
  have he := exponentKnown (j.known hl) (i := k) hk
  refine Says.each (j.known (countKnown hg)) ?_
  intro C t e ht
  let u := j.thenDo t
  have hy := Expr.lit (D := D) (rowKnown (u.known hg) (i := e) ht)
  exact hy.pos.imp ((q.pull u).drop (u.known hz) (u.known hr) (u.known hv) (u.known hc)
    (u.known hs) (t.known ha) (t.known he) hy)

namespace EffectiveUnits

theorem rowsProgram (U : EffectiveUnits D) (q : Data D A) (hz : Knows A z) (hr : Knows A r)
    (hv : Knows A v) (hs : Knows A s) (hb : Knows A b) (hc : Knows A c) :
    Says D A (fun p => U.RowsOK (q.M p) (q.a p) (prior (pages (z p)) (r p))
      (v p) (s p) (b p) (c p)) := by
  unfold RowsOK
  refine Says.each (countKnown hs) ?_
  intro B j i hi
  have hl := rowAtKnown (j.known hs) (j := i) hi
  have ht := U.read (q.pull j) hl (j.known hb)
  exact (leKnown ht.fst (j.known hc)).both
    (casesProgram (q.pull j) (j.known hz) (j.known hr) (j.known hv) (j.known hc)
      (j.known hs) hl ht.snd)

end EffectiveUnits

#print axioms casesProgram
#print axioms EffectiveUnits.rowsProgram
end CubicMin.Machine.Powers
