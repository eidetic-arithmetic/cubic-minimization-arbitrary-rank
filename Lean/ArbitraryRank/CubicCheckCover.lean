import CubicMarkedProgram
import CubicOrbitCodes

/-! Finite verification of candidate separated covers using only linear and tensor identities. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

open Powers

namespace Powers.Sheet
variable {k m : ℕ} {f : Marked (Index k)} {u v : Fin m → Op (Index k)}

def Valid (f : Marked (Index k)) (u v : Fin m → Op (Index k)) : Prop :=
  (∀ i, (u i).comp (u i) = u i ∧ (v i).comp (v i) = v i ∧
    (u i).comp (v i) = 0 ∧ (v i).comp (u i) = 0 ∧
    f.Symmetry ((2:ℝ*) • u i - v i) ∧ u i + v i ≠ 0) ∧
  ∀ i j, i ≠ j → (u i + v i).comp (u j + v j) = 0

theorem Fits.valid {c : Cover f (Fin m)} (h : Fits c u v) : Valid f u v := by
  have hu := funext h.1
  have hv := funext h.2
  rw [← hu,← hv]
  exact ⟨fun i => ⟨LinearMap.ext (c.d i).AA,LinearMap.ext (c.d i).YY,
    LinearMap.ext (c.d i).AY,LinearMap.ext (c.d i).YA,(c.sep i).symmetry,c.nz i⟩,
    fun _ _ h => LinearMap.ext (c.orth h)⟩

theorem Valid.cover (h : Valid f u v) (hu : ∀ i, AlgMap (u i)) (hv : ∀ i, AlgMap (v i)) :
    ∃ c : Cover f (Fin m), Fits c u v := by
  let d (i : Fin m) : Split (Index k) :=
    ⟨u i,v i,DFunLike.congr_fun (h.1 i).1,DFunLike.congr_fun (h.1 i).2.1,
      DFunLike.congr_fun (h.1 i).2.2.1,DFunLike.congr_fun (h.1 i).2.2.2.1⟩
  have hs (i : Fin m) : f.Symmetry (d i).E := (h.1 i).2.2.2.2.1
  exact ⟨⟨d,fun i => ⟨hu i,hv i⟩,fun i => (hs i).separated,
    fun i => (h.1 i).2.2.2.2.2,fun i j e => DFunLike.congr_fun (h.2 i j e)⟩,
    fun _ => rfl,fun _ => rfl⟩

theorem Fits.unique {c c' : Cover f (Fin m)} (h : Fits c u v) (h' : Fits c' u v) : c = c' := by
  have e : c.d = c'.d := by
    funext i
    have a := (h.1 i).trans (h'.1 i).symm
    have b := (h.2 i).trans (h'.2 i).symm
    suffices ∀ s t : Split (Index k), s.A = t.A → s.Y = t.Y → s = t from this _ _ a b
    rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩
    exact fun hx hy => (Split.mk.injEq ..).mpr ⟨hx,hy⟩
  cases c;cases c'
  exact (Cover.mk.injEq ..).mpr e

end Powers.Sheet

variable {k m : A → ℕ} {hk : Knows A k} {hm : Knows A m}
  {f : (p : A) → Marked (Index (k p))}
  {u v : (p : A) → Fin (m p) → Op (Index (k p))}

def Blocks (D : Dialect) (hk : Knows A k) (_hm : Knows A m)
    (u : (p : A) → Fin (m p) → Op (Index (k p))) : Prop :=
  ∀ ⦃B : Context⦄ (j : Pull D B A) (i : (p : B) → Fin (m (j p))), Idx i →
    Maps D (Shape.time (j.known hk)) (Shape.time (j.known hk)) (fun p => u (j p) (i p))

theorem Blocks.pull (h : Blocks D hk hm u) (j : Pull D B A) :
    Blocks D (j.known hk) (j.known hm) (fun p => u (j p)) :=
  fun ⦃_⦄ r => h (j.thenDo r)

theorem Blocks.cong (h : Blocks D hk hm u) (e : ∀ p i, u p i = v p i) :
    Blocks D hk hm v := (show u = v from funext fun p => funext (e p)) ▸ h

theorem Blocks.valid (H : Mark D (Shape.time hk) f) (h : Blocks D hk hm u)
    (g : Blocks D hk hm v) : Says D A (fun p => Sheet.Valid (f p) (u p) (v p)) := by
  unfold Sheet.Valid
  refine Says.both (Says.each hm ?_) (Says.each hm ?_)
  · intro B j i hi
    have a := h j i hi
    have b := g j i hi
    have he := (H.pull j).symmetry ((a.smul Expr.two).sub b)
    exact ((a.comp a).eq a).both (((b.comp b).eq b).both (((a.comp b).eq Maps.zero).both
      (((b.comp a).eq Maps.zero).both (he.both ((a.add b).eq Maps.zero).no))))
  intro B j i hi
  refine Says.each (j.known hm) ?_
  intro C r l hl
  have hi' : (Shape.fin (j.known hm)).Slot i := hi
  have hl' : (Shape.fin (r.known (j.known hm))).Slot l := hl
  have e := Shape.Slot.same (D := D) (hi'.pull r) hl'
  have a := (h j i hi).add (g j i hi)
  have b := (h (j.thenDo r) l hl).add (g (j.thenDo r) l hl)
  exact e.no.imp (((a.pull r).comp b).eq Maps.zero)

theorem Blocks.ifCover {P : (p : A) → Cover (f p) (Fin (m p)) → Prop}
    (H : Mark D (Shape.time hk) f) (h : Blocks D hk hm u) (g : Blocks D hk hm v)
    (hu : ∀ p i, AlgMap (u p i)) (hv : ∀ p i, AlgMap (v p i))
    (body : ∀ {B : Context} (j : Pull D B A)
      (c : (p : B) → Cover (f (j p)) (Fin (m (j p)))),
      Blocks D (j.known hk) (j.known hm) (fun p i => ((c p).d i).A) →
      Blocks D (j.known hk) (j.known hm) (fun p i => ((c p).d i).Y) →
      Says D B (fun p => P (j p) (c p))) :
    Says D A (fun p => ∀ c, Sheet.Fits c (u p) (v p) → P p c) := by
  let Q p := ∀ c, Sheet.Fits c (u p) (v p) → P p c
  refine ((Blocks.valid H h g).guarded (Q := Q) ?_).congr
    fun _ => ⟨fun he c hc => he hc.valid c hc,fun he _ => he⟩
  intro B j he
  choose c hc using fun p => (he p).cover (hu _) (hv _)
  refine (body j c ((h.pull j).cong fun p i => ((hc p).1 i).symm)
    ((g.pull j).cong fun p i => ((hc p).2 i).symm)).congr ?_
  exact fun p => ⟨fun hs _ hd => (hc p).unique hd ▸ hs,fun hs => hs _ (hc p)⟩

#print axioms Powers.Sheet.Valid.cover
#print axioms Blocks.ifCover
end CubicMin.Machine
