import CubicEffectiveFrame
import CubicBatchProgram
import CubicWordsProgram
import CubicTiltTest

/-! Compile the first and second frame conditions from the effective affine input. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

namespace Frames
variable {k r b : A → ℕ} {hk : Knows A k} {x y : (p : A) → Space (Index (k p))}
  {X : (p : A) → Entries (Index (k p)) (Index (k p))}

theorem value (hr : Knows A r) (hx : Vector D (Shape.time hk) x) :
    Expr D A (fun p => row D (k p) (r p) (x p)) := by
  simp only [eval]
  refine (Shape.time hk).sum ?_
  intro B j i hi
  exact (Expr.lit ((j.known hr).field hi)).mul (hx j i hi)

theorem exception (hr : Knows A r) (hx : Vector D (Shape.time hk) x) :
    Expr D A (fun p => normal (k p) (r p) (x p)) := by
  simp only [normal,RCF.Level.eval]
  refine (Shape.time hk).sum ?_
  intro B j i hi
  exact (Expr.signed ((j.known hr).field hi)).mul (hx j i hi)

namespace Effective
variable (F : Effective D)

theorem clear (hr : Knows A r) (hx : Vector D (Shape.time hk) x) :
    Says D A (fun p => (F.atlas (k p)).Clear (r p) (x p)) := by
  have hl := (hk.zip hr F.computes).snd
  refine (Says.each hl.length (P := fun p i =>
    normal (k p) ((F.table (k p) (r p)).2.get i) (x p) ≠ 0) ?_).congr ?_
  · intro B j i hi
    exact (exception (Reads.get (i := i) (j.known hl) hi)
      (hk := j.known hk) (hx.pull j)).ne Expr.zero
  intro p
  change _ ↔ ∀ a ∈ (exceptions (k p) (F.table (k p) (r p)).2).toFinset, a (x p) ≠ 0
  simp only [exceptions,List.mem_toFinset,List.mem_map]
  constructor
  · rintro h _ ⟨i,hi,rfl⟩
    obtain ⟨u,rfl⟩ := List.mem_iff_get.mp hi
    exact h u
  exact fun h i => h _ ⟨_,List.get_mem _ i,rfl⟩

theorem bounds (hr : Knows A r) (hx : Vector D (Shape.time hk) x)
    (hX : Vector D ((Shape.time hk).prod (Shape.time hk)) X) (hs : ∀ p, StdV (X p)) :
    Says D A (fun p => (F.atlas (k p)).Bounds (r p) (x p) (X p)) := by
  have hc := (Expr.nat (D := D) (A := A) (hk.zip hr F.computes).fst).mul hx.gauge
  unfold FrameBook.Bounds
  refine (hX.inj hs).both ?_
  refine Says.through hr ?_
  intro B j _ hi
  have ha := value hi (hk := j.known hk) (hx.pull j)
  refine (Shape.time (j.known hk)).all ?_
  intro C l _ ht
  let u := j.thenDo l
  have hY := Maps.ofEntries (s := Shape.time hk) (t := Shape.time hk) hX
  have hd := value (l.known hi) (hk := u.known hk)
    ((hY.pull u).apply (Vector.unit ht))
  have hv := hd.div (ha.pull l)
  refine (hd.eq ((ha.pull l).mul hv)).both (Says.through (u.known hr) ?_)
  intro E w _ hm
  exact (((hv.abs.pull w).pow hm).pow (Reads.const 2)).le ((hc.pull u).pull w)

theorem trial (hr : Knows A r) (hb : Knows A b) (hx : Vector D (Shape.time hk) x) :
    Says D A (fun p => (F.atlas (k p)).Trial (r p) (b p) (x p)) := by
  refine Says.exV ((Shape.time hk).prod (Shape.time hk)) (P := fun p X =>
    (F.atlas (k p)).Bounds (r p) (x p) X ∧ DiscreteAt (b p) X) ?_
  intro B j _ hX hs
  exact (F.bounds (hk := j.known hk) (j.known hr) (hx.pull j) hX hs).both
    (hX.discreteAt (j.known hb))

theorem retest {g : (p : A) → Finset (Op (Index (k p)))} (hb : Knows A b)
    (hg : Letters D (Shape.time hk) g) (hx : Vector D (Shape.time hk) x)
    (hy : Vector D (Shape.time hk) y) :
    Says D A (fun p => (F.atlas (k p)).Retest (g p) (b p) (x p) (y p)) := by
  unfold FrameBook.Retest
  refine Says.through hb ?_
  intro B j r hr
  have hu := (j.known hk).zip hr F.computes
  have hm : Knows B (fun p => Fintype.card (Index (k (j p))) ^
      ((F.atlas (k (j p))).avoid (r p)).card) := by
    simp only [F.count]
    exact (j.known (Shape.time hk).cardinal).pow hu.snd.length
  refine (F.clear (hk := j.known hk) hr (hx.pull j)).imp ?_
  have h : Letters D (Shape.time (j.known hk)) (fun p => g (j p)) := by
    obtain ⟨f,hf,ef⟩ := hg
    let e (p : B) i := operator D (Shape.time hk) (j p) i
    have hl : Catalog B e (fun p a => a ∈ g (j p)) := ⟨_,j.known hf,fun p => ef (j p)⟩
    refine (hl.bind D (e := operator D (Shape.time (j.known hk))) (R := fun _ a u => u = a)
      ?_).congr (fun _ _ => by simp)
    intro C l he _ hi _
    rw [operator_pull _ l he]
    exact (Maps.fromCode (Shape.time hk) (j.thenDo l) hi).singleton
  refine h.someWord hm ?_
  intro C l _ ha
  exact F.trial (hk := l.known (j.known hk)) (l.known hr) (l.known (j.known hb))
    (ha.apply ((hy.pull j).pull l))

end Effective
end Frames

#print axioms Frames.Effective.bounds
#print axioms Frames.Effective.retest
end CubicMin.Machine
