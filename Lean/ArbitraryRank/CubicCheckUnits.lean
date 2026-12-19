import CubicActionProgram
import CubicRankProgram
import CubicQuantifyMaps

/-! Compile positive and inverse generators and one-sided sign refutations. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

open Powers
variable {k m z w L b : A → ℕ} {hk : Knows A k} {hm : Knows A m}
  {u v : (p : A) → Fin (m p) → Op (Index (k p))}
  {f : (p : A) → Marked (Index (k p))}
  {c : (p : A) → Cover (f p) (Fin (m p))}
  {x y : (p : A) → Space (Index (k p))}

namespace Visible

theorem basis (h : Visible D hk hm c) (hw : Knows A w) (hL : Knows A L) (hz : Knows A z)
    (hu : Blocks D hk hm u) (hv : Blocks D hk hm v)
    (hu' : ∀ p i, ZMap (u p i)) (hv' : ∀ p i, ZMap (v p i)) :
    Says D A (fun p => HasBasis (array D (m p) (m p) (w p))
      (L p) (powers (m p) (z p)) (c p) (u p) (v p)) := by
  unfold HasBasis
  refine (rankFormula hm hw hL hz).both (Says.both (Says.each hm ?_) (Says.each hm ?_))
  · intro B j i hi
    refine Says.each (j.known hm) ?_
    intro C r a ha
    exact (arrayExpr (t := a) (i := fun p => i (r p))
      (r.known (j.known hw)) (r.known hi) ha).pos
  intro B j i hi
  have hp := hu j i hi
  have hn := hv j i hi
  have ha : Vector D (Shape.fin (j.known hm))
      (fun p k => array D (m (j p)) (m (j p)) (w (j p)) k (i p)) :=
    fun ⦃_⦄ r k h' => arrayExpr (i := k) (t := fun p => i (r p))
      (r.known (j.known hw)) h' (r.known hi)
  have ha' : Vector D (Shape.fin (j.known hm))
      (fun p k => (array D (m (j p)) (m (j p)) (w (j p)) k (i p))⁻¹) :=
    fun ⦃_⦄ r k h' => (ha r k h').inv
  refine Says.both (Says.yes.congr fun p => iff_of_true trivial (hu' _ _))
    (Says.both (Says.yes.congr fun p => iff_of_true trivial (hv' _ _)) ?_)
  exact ((h.pull j).action hp ha).both (((h.pull j).action hn ha').both
    (((hn.comp hp).eq Maps.identity).both ((hp.comp hn).eq Maps.identity)))

theorem matching {l q : A → ℕ} (h : Visible D hk hm c) (hl : Knows A l) (hq : Knows A q)
    (hx : Vector D (Shape.time hk) x) (hy : Vector D (Shape.time hk) y) :
    Says D A (fun p => Refutations.Match D (c p) (l p) (q p) (x p) (y p)) := by
  unfold Refutations.Match
  refine Says.each hl ?_
  intro B j i hi
  refine Says.exForm (Shape.time (j.known hk)) ?_
  intro C r _ hu
  refine (hu.eval (((h.lead.apply hx).pull j).pull r)).pos.both ?_
  refine Says.each (r.known (j.known hm)) ?_
  intro E t a ha
  let e := (j.thenDo r).thenDo t
  have he := hu t _ ((h.high e a ha).apply (hy.pull e))
  exact he.eq (arrayExpr (i := fun p => i (r (t p))) (t := a) (e.known hq)
    (t.known (r.known hi)) ha)

theorem allows (h : Visible D hk hm c) (U : Refutations D) (hw : Knows A w) (hb : Knows A b)
    (hx : Vector D (Shape.time hk) x) (hy : Vector D (Shape.time hk) y) :
    Says D A (fun p => U.Allows (c p) (w p) (b p) (x p) (y p)) := by
  unfold Refutations.Allows
  refine Says.through hb ?_
  intro B j _ hl
  refine Says.through (j.known hb) ?_
  intro C r _ hq
  refine Says.through (r.known (j.known hb)) ?_
  intro E t _ ht
  let e := (j.thenDo r).thenDo t
  have hc := ((e.known hm).pair ((e.known hw).pair ((t.known (r.known hl)).pair
    ((t.known hq).pair ht)))).map U.computes
  exact (Says.read hc).imp ((h.pull e).matching (t.known (r.known hl)) (t.known hq)
    (hx.pull e) (hy.pull e)).no

end Visible

#print axioms Visible.basis
#print axioms Visible.allows
end CubicMin.Machine
