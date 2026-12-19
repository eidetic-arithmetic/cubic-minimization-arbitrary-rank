import CubicJet

/-! Transport of the affine equations and their nullity, including
a possible change of the index type of the lattice basis. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open LinearMap Module

abbrev IsoV (ι κ : Type) := Space ι ≃ₗ[ℝ*] Space κ
variable {ι κ η : Type}

namespace Marked

structure Change (f : Marked ι) (g : Marked κ) (e : IsoV ι κ) : Prop where
  time : ∀ x, g.time (e x) = f.time x
  slots : ∀ x y z, g.B (e x) (e y) (e z) = f.B x y z

variable {f : Marked ι} {g : Marked κ} {e : IsoV ι κ} {D : Op ι}

theorem change_pull (f : Marked ι) (e : IsoV κ ι) : Change (f.pull e.toLinearMap) f e :=
  ⟨fun _ => rfl,fun _ _ _ => rfl⟩

theorem Change.symm (h : Change f g e) : Change g f e.symm := by
  constructor
  · intro x
    simpa using (h.time (e.symm x)).symm
  · intro x y z
    simpa using (h.slots (e.symm x) (e.symm y) (e.symm z)).symm

theorem Change.trans {k : Marked η} {d : IsoV κ η} (h : Change f g e) (h' : Change g k d) :
    Change f k (e.trans d) :=
  ⟨fun _ => (h'.time _).trans (h.time _),fun _ _ _ => (h'.slots _ _ _).trans (h.slots _ _ _)⟩

theorem Change.conj (h : Change f g e) (hd : f.Symmetry D) : g.Symmetry (e.conj D) := by
  constructor
  · intro x
    rw [LinearEquiv.conj_apply_apply,h.time,hd.1]
  · intro x y z
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    obtain ⟨c,rfl⟩ := e.surjective z
    simp only [jet_apply, LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,h.slots]
    exact hd.2 _ _ _

variable [Fintype ι] [Fintype κ]

theorem Change.dim_le (h : Change f g e) : f.dim ≤ g.dim := by
  let L : Entries ι ι ≃ₗ[ℝ*] Entries κ κ := entries.symm.trans (e.conj.trans entries)
  have hm (X : Entries ι ι) (hx : X ∈ LinearMap.ker f.equations) :
      L.toLinearMap X ∈ LinearMap.ker g.equations := by
    rw [LinearMap.mem_ker,g.equations_iff]
    change g.Symmetry (lin (mat (e.conj (lin X))))
    rw [lin_mat]
    exact h.conj ((f.equations_iff X).mp (LinearMap.mem_ker.mp hx))
  apply LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap.restrict hm)
  exact fun _ _ he => Subtype.ext (L.injective (congrArg Subtype.val he))

theorem Change.dim_eq (h : Change f g e) : f.dim = g.dim :=
  le_antisymm h.dim_le h.symm.dim_le

theorem pull_dim (f : Marked ι) (e : IsoV κ ι) : (f.pull e.toLinearMap).dim = f.dim :=
  (change_pull f e).dim_eq

/-- A single comparison, with the arithmetic separation tested in
lattice coordinates and the limiting system in the original basis. -/
theorem frame_dim {f₀ : Marked ι} {G : Grid} {T : ℝ*}
    (e : IsoV κ ι) (hT : Huge T) (h : Related (G.Match T)
      (f.pull e.toLinearMap) (f₀.pull e.toLinearMap)) : f₀.dim ≤ f.dim := by
  have hd := h.detect hT
  rwa [pull_dim,pull_dim] at hd

end Marked
#print axioms Marked.frame_dim
end CubicMin
