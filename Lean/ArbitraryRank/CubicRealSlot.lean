import CubicOrbitTriple

/-! Each conjugate block has a unique real slot. Conjugating a grading
therefore preserves the collection of all blocks admitting one. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
open scoped Classical
variable {ι : Type} {F : Tensor ι} {P A S : M ι} {f : Marked ι}
  {u : Space ι}

theorem fixed_of_three {α : Type} [Fintype α] (h : Nat.card α = 3)
    (p : α → α) (hp : Function.Involutive p) : ∃ i, p i = i := by
  let e := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans h)
  let b := fun i => e (p (e.symm i))
  have hb (i) : b (b i) = i := by simp [b,hp _]
  have ht : ∀ f : Fin 3 → Fin 3, (∀ i, f (f i) = i) → ∃ i, f i = i := by decide
  obtain ⟨i,hi⟩ := ht b hb
  exact ⟨e.symm i,e.injective (hi.trans (e.apply_symm_apply _).symm)⟩

theorem order_three {α : Type} [Fintype α] (h : Nat.card α = 3) (x : α) :
    ∃ e : Fin 3 ≃ α, e 0 = x := by
  let e := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans h)).symm
  exact ⟨e.trans (Equiv.swap (e 0) x),Equiv.swap_apply_left ..⟩

namespace Tensor

def Good (F : Tensor ι) (P : M ι) : Prop := ∃ A, F.RealGrade P A

theorem Good.atom (h : F.Good P) : F.Atom P := by
  obtain ⟨A,hA⟩ := h
  exact hA.atom

variable [Fintype ι]

theorem Good.finite (hf : F.Faithful) : Set.Finite {P | F.Good P} :=
  (Atom.finite hf).subset fun _ h => Good.atom h

theorem RealGrade.real_slot (h : F.RealGrade P A) (he : Extension f F) (hu : f.Axis u)
    [Nonempty (Fiber P A S)] : ∃ i : Fiber P A S, F.RealGrade S (Fiber.proj i) := by
  obtain ⟨i⟩ := ‹Nonempty (Fiber P A S)›
  have hs := Fiber.atom i h.atom
  let p : Equiv.Perm (Fiber P A S) := Fiber.change cc (hs.real he hu)
  have hp : Function.Involutive p := by
    intro j;apply Fiber.ext
    change twist cc (twist cc (Fiber.proj j)) = _
    rw [twist_cc]
  obtain ⟨j,hj⟩ := fixed_of_three (Fiber.three h he hu) p hp
  exact ⟨j,Fiber.grade j h.toGrade,hs,congrArg Fiber.proj hj⟩

theorem Good.conjugate (h : F.Good P) (he : Extension f F) (hu : f.Axis u) (g : G) :
    F.Good (twist g P) := by
  obtain ⟨A,hA⟩ := h
  have : Nonempty (Fiber P A (twist g P)) := ⟨Fiber.ofTwist A g rfl⟩
  obtain ⟨i,hi⟩ := hA.real_slot he hu (S := twist g P)
  exact ⟨_,hi⟩

theorem RealGrade.translate (h : F.RealGrade P A) (he : Extension f F) (hu : f.Axis u)
    {B : M ι} (hb : F.RealGrade S B) (g : G) (hg : twist g P = S) :
    ∃ r, twist r P = S ∧ twist r A = B := by
  have : Nonempty (Fiber P A S) := ⟨Fiber.ofTwist A g hg⟩
  obtain ⟨i,hi⟩ := h.real_slot he hu (S := S)
  obtain ⟨k,h1,h2⟩ := Fiber.repr i
  exact ⟨k,h1,h2.trans (hi.unique he hu hb.toGrade hb.real)⟩

end Tensor
#print axioms Tensor.Good.conjugate
end CubicMin.Galois
