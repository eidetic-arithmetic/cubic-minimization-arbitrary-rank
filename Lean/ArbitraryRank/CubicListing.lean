import CubicAtlas
import Mathlib.Algebra.AlgebraicCard

/-! The template enumeration has a countable domain. This supplies
an abstract listing. The effective listing in the paper uses algebraic
numbers with isolating data and finite Galois groups. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
variable {ι β : Type} [Fintype ι] [Fintype β]

theorem numbers_countable : Countable K := by
  apply Set.countable_univ_iff.mp
  exact (Algebraic.countable ℚ K).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x

theorem Layout.countable : Countable (Layout ι β) := by
  let : Countable K := numbers_countable
  let vals := fun L : Layout ι β => fun (i : β) (j : Fin 3) (s t : ι) => L.slot i j (e s) t
  suffices Function.Injective vals from this.countable
  intro a b h
  have hs : a.slot = b.slot := by
    funext i j
    exact ext_e fun s => funext fun t => congrFun (congrFun (congrFun (congrFun h i) j) s) t
  have hp : a.part = b.part := by
    funext i
    apply LinearMap.ext
    intro v
    rw [← a.sum,← b.sum,hs]
  cases a;cases b
  simp only [Layout.mk.injEq]
  exact ⟨hp,hs⟩

def listing : Listing := by
  let enc (k m) : Encodable (Layout (Index k) (Fin m)) :=
    @Encodable.ofCountable _ Layout.countable
  exact ⟨fun k m => @Encodable.decode _ (enc k m),
    fun {k m} L => ⟨_,@Encodable.encodek _ (enc k m) L⟩⟩

#print axioms listing
end CubicMin.Galois
