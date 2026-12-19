import CubicRealProject

/-! Finite tuple binders, including the empty tuple. The new coordinate
is moved to none and the rest are bound recursively. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
variable {Γ ι : Type} {n : ℕ}

def separate : Γ ⊕ Fin (n+1) → Option Γ ⊕ Fin n
  | .inl i => .inl (some i)
  | .inr j => Fin.cases (.inl none) Sum.inr j

theorem separate_eq (y : Env Γ) (x : ℝ) (z : Env (Fin n)) :
    Sum.elim (put y x) z ∘ separate = Sum.elim y (Fin.cons x z) := by
  funext i
  cases i with
  | inl => rfl
  | inr j => cases j using Fin.cases <;> simp [separate,put]

def bindFin : (k : ℕ) → {Δ : Type} → {p : Env (Δ ⊕ Fin k) → Prop} → Test p →
    Test fun y => ∀ z, p (Sum.elim y z)
  | 0, Δ, p, a => by
    let j : Δ ⊕ Fin 0 → Δ := Sum.elim id Fin.elim0
    have he (y : Env Δ) (z : Env (Fin 0)) : y ∘ j = Sum.elim y z := by
      funext i
      cases i with
      | inl => rfl
      | inr k => exact Fin.elim0 k
    exact Test.congr (a.rename j) fun y =>
      ⟨fun h z => he y z ▸ h,fun h => (he y 0).symm ▸ h 0⟩
  | k+1, Δ, p, a => by
    refine Test.congr (allAt (bindFin k (a.rename separate))) fun y => ?_
    constructor
    · intro h z
      have ht := h (z 0) (Fin.tail z)
      rw [separate_eq,Fin.cons_self_tail] at ht
      exact ht
    · intro h x z
      rw [separate_eq]
      exact h _

def bind [Fintype ι] {p : Env (Γ ⊕ ι) → Prop} (a : Test p) :
    Test fun y => ∀ z, p (Sum.elim y z) := by
  let e := Fintype.equivFin ι
  let j : Γ ⊕ ι → Γ ⊕ Fin (Fintype.card ι) := Sum.map id e
  have he (y : Env Γ) (z : Env (Fin (Fintype.card ι))) :
      Sum.elim y z ∘ j = Sum.elim y (z ∘ e) := by
    funext i
    cases i <;> rfl
  refine Test.congr (bindFin (Fintype.card ι) (a.rename j)) fun y => ?_
  constructor
  · intro h z
    have ht := h (z ∘ e.symm)
    rw [he,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] at ht
    exact ht
  · intro h z
    rw [he]
    exact h _

#print axioms bind
end CubicMin.RealQE
