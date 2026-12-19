import CubicCheckCover
import CubicWordsProgram

/-! Test both orders of each action identity in finite coordinates. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

open Powers
variable {k m z : A → ℕ} {hk : Knows A k} {hm : Knows A m}
  {u v : (p : A) → Fin (m p) → Op (Index (k p))}
  {f : (p : A) → Marked (Index (k p))}
  {c : (p : A) → Cover (f p) (Fin (m p))}
  {g : (p : A) → Op (Index (k p))} {t : (p : A) → Space (Fin (m p))}

theorem Blocks.alg (D : Dialect) (hk : Knows A k) (hm : Knows A m) (hz : Knows A z) :
    Blocks D hk hm (fun p => readFamily D.coeff (k p) (m p) (z p)) := by
  intro B j i hi
  refine Maps.ofEntries (X := fun p a => D.coeff (fieldAt (fieldAt
    (fieldAt (z (j p)) (i p).val) (col a.1)) (col a.2))) ?_
  intro C r a ha
  change ((Shape.time (r.known (j.known hk))).prod (Shape.time (r.known (j.known hk)))).Slot a at ha
  exact Expr.lit (((r.known ((j.known hz).field hi)).field ha.left).field ha.right)

theorem Blocks.int (D : Dialect) (hk : Knows A k) (hm : Knows A m) (hz : Knows A z) :
    Blocks D hk hm (fun p => readFamily integral (k p) (m p) (z p)) := by
  intro B j i hi
  refine Maps.ofEntries (X := fun p a => integral (fieldAt (fieldAt
    (fieldAt (z (j p)) (i p).val) (col a.1)) (col a.2))) ?_
  intro C r a ha
  change ((Shape.time (r.known (j.known hk))).prod (Shape.time (r.known (j.known hk)))).Slot a at ha
  exact Expr.signed (((r.known ((j.known hz).field hi)).field ha.left).field ha.right)

theorem Blocks.sum (h : Blocks D hk hm u) :
    Maps D (Shape.time hk) (Shape.time hk) (fun p => ∑ i, u p i) := by
  intro B j a ha
  simp only [mat,LinearMap.sum_apply,Finset.sum_apply]
  refine Expr.sum (j.known hm) ?_
  intro C r i hi
  exact (h (j.thenDo r) i hi).slots.get (ha.pull r)

theorem Blocks.add (h : Blocks D hk hm u) (h' : Blocks D hk hm v) :
    Blocks D hk hm (fun p i => u p i + v p i) :=
  fun ⦃_⦄ j i hi => (h j i hi).add (h' j i hi)

theorem Blocks.letters (h : Blocks D hk hm u) (h' : Blocks D hk hm v) :
    Letters D (Shape.time hk) (fun p => Powers.letters (u p) (v p)) :=
  (Letters.image (s := Shape.time hk) (D := D) (Shape.fin hm) (u := u) (fun j i hi => h j i hi)).union
    (Letters.image (s := Shape.time hk) (D := D) (Shape.fin hm) (u := v) (fun j i hi => h' j i hi))

structure Visible (D : Dialect) (hk : Knows A k) (hm : Knows A m)
    {f : (p : A) → Marked (Index (k p))} (c : (p : A) → Cover (f p) (Fin (m p))) : Prop where
  mark : Mark D (Shape.time hk) f
  high : Blocks D hk hm (fun p i => ((c p).d i).A)
  low : Blocks D hk hm (fun p i => ((c p).d i).Y)

namespace Visible

theorem pull (h : Visible D hk hm c) (j : Pull D B A) :
    Visible D (j.known hk) (j.known hm) (fun p => c (j p)) :=
  ⟨h.mark.pull j,h.high.pull j,h.low.pull j⟩

theorem rest (h : Visible D hk hm c) :
    Maps D (Shape.time hk) (Shape.time hk) (fun p => (c p).rest) :=
  Maps.identity.sub (h.high.add h.low).sum

theorem lead (h : Visible D hk hm c) :
    Maps D (Shape.time hk) (Shape.time hk) (fun p => (c p).lead) :=
  h.high.sum

theorem action (h : Visible D hk hm c)
    (hg : Maps D (Shape.time hk) (Shape.time hk) g) (ht : Vector D (Shape.fin hm) t) :
    Says D A (fun p => (c p).Action (g p) (t p)) := by
  have h1 := h.mark.keeps hg
  have h2 := (hg.comp h.rest).eq h.rest
  have h3 := (h.rest.comp hg).eq h.rest
  have h4 : Says D A (fun p => ∀ i, 0 < t p i ∧
      (g p).comp ((c p).d i).A = t p i • ((c p).d i).A ∧
      ((c p).d i).A.comp (g p) = t p i • ((c p).d i).A ∧
      (g p).comp ((c p).d i).Y = ((c p).d i).Y.comp (g p)) := by
    refine (Shape.fin hm).all ?_
    intro B j i hi
    have a := h.high j i hi
    have b := h.low j i hi
    have g' := hg.pull j
    have d := ht j i hi
    exact d.pos.both (((g'.comp a).eq (a.smul d)).both
      (((a.comp g').eq (a.smul d)).both ((g'.comp b).eq (b.comp g'))))
  refine (h1.both (h2.both (h3.both h4))).congr ?_
  intro p
  constructor
  · rintro ⟨⟨h₁,h₂⟩,a,b,e⟩
    exact ⟨h₁,h₂,DFunLike.congr_fun a,DFunLike.congr_fun b,fun i => (e i).1,
      fun i => DFunLike.congr_fun (e i).2.1,fun i => DFunLike.congr_fun (e i).2.2.1,
      fun i => DFunLike.congr_fun (e i).2.2.2⟩
  intro e
  exact ⟨⟨e.time,e.preserves⟩,LinearMap.ext e.left,LinearMap.ext e.right,fun i =>
    ⟨e.pos i,LinearMap.ext (e.high i),LinearMap.ext (e.high' i),LinearMap.ext (e.low i)⟩⟩

end Visible

#print axioms Blocks.letters
#print axioms Visible.action
end CubicMin.Machine
