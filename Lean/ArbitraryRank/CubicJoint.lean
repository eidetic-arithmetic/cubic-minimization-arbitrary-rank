import CubicWeights

/-! On the limiting support the retractions are coordinate projections.
Consequently the projection is determined by its range. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
variable {ι σ : Type} [Fintype σ] {A : σ → M ι} {P L : M ι} {v : V ι}

namespace System
variable (h : System P L A)
include h

theorem span (hv : P v = v) : v ∈ Submodule.span K {u | Joint P A u} := by
  by_cases hn : v = 0
  · rw [hn];exact Submodule.zero_mem _
  exact (h.balance hv hn).2.2

theorem vanishes (hv : P v = v) : L v = 0 := by
  by_cases hn : v = 0
  · rw [hn,map_zero]
  exact (h.balance hv hn).2.1

theorem commute (i j) (hv : P v = v) : A i (A j v) = A j (A i v) := by
  have hs := h.span hv
  clear hv
  induction hs using Submodule.span_induction with
  | mem x hx =>
    rcases hx.2.2.2 i with hi|hi <;> rcases hx.2.2.2 j with hj|hj <;>
      simp only [hi,hj,map_zero]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | smul _ _ _ hx => rw [map_smul,map_smul,map_smul,map_smul,hx]

theorem unique (i j) (hi : ∀ v, A i (P v) = A i v) (hj : ∀ v, A j (P v) = A j v)
    (hid : ∀ v, P (P v) = P v)
    (hij : ∀ v, A i (A j v) = A j v) (hji : ∀ v, A j (A i v) = A i v) :
    A i = A j := by
  apply LinearMap.ext;intro v
  have he := h.commute i j (hid v)
  rw [hi,hj,hij,hji] at he
  exact he.symm

theorem common [Nonempty σ] (hv : ∀ i, A i v = v) : v = 0 := by
  classical
  by_contra hn
  obtain ⟨i⟩ := ‹Nonempty σ›
  have hp := h.into i v
  rw [hv] at hp
  have h1 := (h.balance hp hn).1
  have ht : support A v = Finset.univ := by ext k;simp [support,hv]
  rw [charge,ht,Finset.card_univ] at h1
  have := Fintype.card_pos (α := σ)
  omega

end System
#print axioms System.unique
end CubicMin.Galois
