import CubicRelBound
import CubicEncoding

/-! A bounded search certifies a relation cutoff. Every larger cutoff also works. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois



variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : κ → ι → ℝ*} {b : ℕ}

def series (a : ℕ) (i : ℕ) := integer (fieldAt a i)

def Test (x : κ → ι → ℝ*) (b : ℕ) :=
  ∃ D ≤ b, ∃ d ≤ b, ∃ a ≤ b, 0 < D ∧ (∀ j i, Equation D d (series a) (x j i)) ∧
    limit D d (Fintype.card ι) (Fintype.card κ) (series a) ≤ b

theorem Test.bound (h : Test x b) (hp : ∀ j i, 0 < x j i) (ha : ∀ j i, Alg (x j i)) :
    Bound x b := by
  obtain ⟨D,-,d,-,a,-,hD,he,hl⟩ := h
  exact ⟨hp,ha,D,d,hD,series a,he,hl⟩

theorem eventually_test (ha : ∀ j i, Alg (x j i)) : ∃ c, ∀ b ≥ c, Test x b := by
  obtain ⟨D,d,hD,f,hf⟩ := data ha
  let a := arrayCode (fun j : Fin (d+1) => signedCode (f j))
  have he (i : ℕ) (hi : i ∈ Finset.range (d+1)) : series a i = f i := by
    let j : Fin (d+1) := ⟨i,Finset.mem_range.mp hi⟩
    change series a j.val = f j.val
    simp [series,a]
  let L := limit D d (Fintype.card ι) (Fintype.card κ) (series a)
  refine ⟨D+d+a+L,fun b hb => ⟨D,by omega,d,by omega,a,by omega,hD,?_,by change L ≤ b;omega⟩⟩
  intro j i
  refine (hf j i).trans (Finset.sum_congr rfl fun k hk => ?_)
  rw [he k hk]

#print axioms Test.bound
#print axioms eventually_test
end CubicMin.Machine.Relation
