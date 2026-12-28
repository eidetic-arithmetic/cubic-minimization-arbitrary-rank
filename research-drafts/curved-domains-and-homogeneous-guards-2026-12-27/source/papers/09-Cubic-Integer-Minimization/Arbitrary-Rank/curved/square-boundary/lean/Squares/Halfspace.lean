import Squares.Cyclic

/-! Affine constraints. No height is needed when the charge is identically zero. -/
noncomputable section
namespace Squares.One.Lattice
open Set
variable {I : Type} [Fintype I] {f : MvPolynomial I ℤ}

theorem halfspace (hf : f.totalDegree ≤ 3) (L : Charge I) (c : ℚ) :
    Resolved {z | L z + c ≤ 0} (fun z => MvPolynomial.eval z f) := by
  by_cases nz : ∃ z ∈ (⊤ : Submodule ℤ (I → ℤ)), L z ≠ 0
  · obtain ⟨u,_,hu,steps⟩ := generator L ⊤ nz
    let b := ⌈c / -L u⌉
    have criterion (z : I → ℤ) (k : ℤ) (hz : L z = (k : ℚ)*L u) :
        L z + c ≤ 0 ↔ b ≤ k := by
      rw [hz,Int.ceil_le,div_le_iff₀ (neg_pos.mpr hu)]
      constructor <;> intro h <;> linarith only [h]
    have eq : {z | L z + c ≤ 0} = {z | ∃ k ≥ b, L z = (k : ℚ)*L u} := by
      ext z
      constructor
      · intro hz
        obtain ⟨k,hk⟩ := steps z (by simp)
        exact ⟨k,(criterion z k hk).mp hz,hk⟩
      rintro ⟨k,hk,he⟩
      exact (criterion z k he).mpr hk
    rw [eq]
    exact halfline hf L u hu.ne b
  have hL (z) : L z = 0 := by
    by_contra! bad
    exact nz ⟨z,by simp,bad⟩
  by_cases hc : c ≤ 0
  · have eq : {z | L z + c ≤ 0} = univ := by ext; simp [hL,hc]
    rw [eq]
    exact whole hf
  have eq : {z | L z + c ≤ 0} = ∅ := by ext; simp [hL,hc]
  rw [eq]
  exact Resolved.empty _

theorem affine (hf : f.totalDegree ≤ 3) (L : Charge I) (c : ℚ) (bd : Bool) :
    Resolved {z | if bd then L z + c = 0 else L z + c ≤ 0}
      (fun z => MvPolynomial.eval z f) := by
  cases bd
  · exact halfspace hf L c
  simpa only [ite_true,eq_neg_iff_add_eq_zero] using level hf L (-c)

end Squares.One.Lattice
