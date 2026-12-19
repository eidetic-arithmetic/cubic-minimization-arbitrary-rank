import CubicUnitTest
import CubicCongruence

/-! A finite list of algebraic templates suffices at each stage.
The indexing is independent of the input and the marked tensor.
At a given template there is at most one assigned real cover. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter

namespace Galois
variable {ι β : Type} [Fintype ι] {f : Marked ι} {F : Tensor ι}
  {L : Layout ι β} {c d : Cover f β}

theorem Assigned.unique (h : Assigned L F c) (h' : Assigned L F d) : c = d := by
  have hd : c.d = d.d := by
    funext i
    have ha := ((h.lead i).iff (h'.lead i)).mpr rfl
    have hb := ((h.part i).iff (h'.part i)).mpr rfl
    rw [Split.block,Split.block,ha,add_right_inj] at hb
    suffices ∀ s t : Split ι, s.A = t.A → s.Y = t.Y → s = t from
      this _ _ ha hb
    rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩
    simp
    exact And.intro
  cases c;cases d
  simp only [Cover.mk.injEq]
  exact hd

/-- An enumeration of arrays of algebraic projections. Each entry is
a template before any compatibility check with the input tensor. -/
structure Listing where
  get : (k m j : ℕ) → Option (Layout (Index k) (Fin m))
  all : ∀ {k m} (L : Layout (Index k) (Fin m)), ∃ j, get k m j = some L

/-- A full lattice for each compatible template. -/
abbrev Supply := ∀ {k m : ℕ} {f : Marked (Index k)} {L : Layout (Index k) (Fin m)}
  {c : Cover f (Fin m)}, Assigned L (Extension.tensor f) c → c.Group

end Galois

namespace Model
variable {ι κ : Type} {p : Model ι κ} {y : Space ι}

def rows (p : Model ι κ) (j : κ) : Form (Option ι) := (p.wall j).comp spatial

theorem std_rows (p : Model ι κ) (j) : StdL (p.rows j) :=
  fun _ hx => p.realW j (fun i => hx (some i))

variable [Fintype ι] [Fintype κ]

theorem Chart.recover {m} {c : Cover p.marked (Fin m)} (G : c.Group)
    {D : FrameBook (Option ι)} {v : ℕ → Space ι} (h : p.Chart y)
    (hc : c.Full) (hv : TrackV v y) (ht : ∀ᶠ b in along, G.Test D p.rows b (aff (v b))) :
    ∃ w, ZedV w ∧ p.K w ∧ p.F w = p.F y := by
  obtain ⟨d,z,hf⟩ := h.flag
  obtain ⟨w,hw,he,hb,hp⟩ := G.recover (h.axis hf) hf.real.hor (h.directions hf)
    (h.depth hf) (h.tube hf) hc h.free.aff p.std_rows (fun j => h.deep j) hv.aff ht
  refine ⟨spatial w,fun i => hw (some i),fun j => (hp j).le,?_⟩
  have hh : aff (spatial w) = w := by
    have ht : w none = 1 := he
    funext j
    cases j with
    | none => exact ht.symm
    | some _ => rfl
  rw [← hh,p.marked_aff,p.marked_aff] at hb
  linarith only [hb]

end Model

namespace Galois
variable {k m : ℕ} {κ : Type} [Fintype κ] {p : Model (Fin k) κ} {y : Space (Fin k)}
  {v : ℕ → Space (Fin k)} {D : FrameAtlas} {A : Listing} {U : Supply}

/-- At stage b only the first b templates in each size up to b are inspected.
For a fixed array the real cover is determined by its first projections. -/
def Screens (A : Listing) (U : Supply) (D : FrameAtlas) (p : Model (Fin k) κ)
    (b : ℕ) (y : Space (Fin k)) : Prop :=
  ∀ m ≤ b, ∀ j ≤ b, ∀ L, A.get k m j = some L → ∀ c,
    ∀ h : Assigned L (Extension.tensor p.marked) c, (U h).Test (D k) p.rows b (aff y)

omit [Fintype κ] in
theorem screens (hD : D.Lattice) (hy : ZedV y) (A : Listing) (U : Supply)
    (p : Model (Fin k) κ) (b) : Screens A U D p b y := by
  intro m _ j _ L _ c h
  exact (U h).test (hD k) rfl hy.aff p.rows b

theorem recover (hy : p.Chart y) (hv : TrackV v y)
    (ht : ∀ᶠ b in along, Screens A U D p b (v b)) :
    ∃ w, ZedV w ∧ p.K w ∧ p.F w = p.F y := by
  obtain ⟨d,z,hf⟩ := hy.flag
  obtain ⟨m,L,c,hc,hs⟩ := (Extension.lift hy.rational.marked).layout (hy.axis hf)
  obtain ⟨j,hj⟩ := A.all L
  apply hy.recover (D := D k) (U hs) hc hv
  filter_upwards [ht,eventually_nat m,eventually_nat j] with b hb hm hj'
  exact hb m hm j hj' L hj c hs

end Galois
#print axioms Galois.Assigned.unique
#print axioms Galois.recover
end CubicMin
