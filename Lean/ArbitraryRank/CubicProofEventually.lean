import CubicProofDerivation
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-! A common cutoff across finitely many families of requests. The finite proof may grow with the cutoff. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical
open Filter


def AtLarge (T : Rule) (F : ℕ → Book → Prop) :=
  ∀ᶠ c in atTop, BuildsProof T (F c)

variable {T : Rule} {F H : ℕ → Book → Prop}

theorem AtLarge.weaken (h : AtLarge T F) (he : ∀ c P, F c P → H c P) : AtLarge T H :=
  h.mono fun c hc => hc.weaken (he c)

theorem AtLarge.guard {B : Prop} (h : B → AtLarge T F) :
    AtLarge T (fun c P => B → F c P) := by
  by_cases hb : B
  · exact (h hb).weaken fun _ _ hf _ => hf
  exact Eventually.of_forall fun _ => BuildsProof.pure fun _ b => (hb b).elim

theorem AtLarge.every {ι : Type} [Fintype ι] {G : ℕ → Book → ι → Prop} (ht : Grows T)
    (h : ∀ i, AtLarge T (fun c P => G c P i)) :
    AtLarge T (fun c P => ∀ i, G c P i) := by
  have he : ∀ᶠ c : ℕ in atTop, ∀ i, BuildsProof T (fun P => G c P i) := eventually_all.mpr h
  exact he.mono fun c hc => BuildsProof.every (G := G c) ht hc

theorem AtLarge.after {b : ℕ} (h : AtLarge T F) :
    AtLarge T (fun c P => b ≤ c ∧ F c P) :=
  (h.and (eventually_ge_atTop b)).mono fun _ hh => hh.1.weaken fun _ hp => ⟨hh.2,hp⟩

#print axioms AtLarge.every
#print axioms AtLarge.after
end CubicMin.Machine.Powers
