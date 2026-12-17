import CubicTernaryResidualPresentation
import Mathlib.FieldTheory.PrimitiveElement

namespace CubicTernaryOrderGenerator
open NumberField IntermediateField
open scoped IntermediateField
variable {K : Type*} [Field K] [NumberField K]

theorem primitive (b : Basis (Fin 3) ℚ K) (degree : Module.finrank ℚ K=3)
    (D : ℤ) (nz : D≠0) : ∃ i : Fin 3, ℚ⟮(D:K)*b i⟯=⊤ := by
  classical
  let L : IntermediateField ℚ K := ⊥
  have hD : (D:K)≠0 := by exact_mod_cast nz
  have exists_out : ∃ i,(D:K)*b i∉L := by
    by_contra! allmem
    have mem (i) : b i∈L := by
      have h := L.mul_mem (L.inv_mem (L.intCast_mem D)) (allmem i)
      simpa [←mul_assoc,hD] using h
    have every : L=⊤ := by
      apply top_unique; intro x _; rw [←b.sum_repr x]
      exact L.sum_mem fun i _ => L.toSubalgebra.smul_mem (mem i) _
    have one := IntermediateField.finrank_bot (F:=ℚ) (E:=K)
    change Module.finrank ℚ L=1 at one
    rw [every,IntermediateField.finrank_top',degree] at one; omega
  obtain ⟨i,hi⟩ := exists_out
  let A := ℚ⟮(D:K)*b i⟯
  have tower := Module.finrank_mul_finrank ℚ A K
  rw [degree] at tower
  have divides : Module.finrank ℚ A ∣ 3 := ⟨_,tower.symm⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp divides with h|h
  · exact (hi (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp h)).elim
  · refine ⟨i,IntermediateField.eq_of_le_of_finrank_eq le_top ?_⟩
    rw [IntermediateField.finrank_top',degree]; exact h

theorem generator (b : Basis (Fin 3) ℚ K) (degree : Module.finrank ℚ K=3)
    (D : ℤ) (nz : D≠0) (integral : ∀ i,IsIntegral ℤ ((D:K)*b i)) (B : ℕ)
    (height : ∀ (φ : K →+* ℂ) i,‖φ ((D:K)*b i)‖≤(2:ℝ)^B) :
    ∃ (p : PowerBasis ℚ K) (i : Fin 3),p.dim=3 ∧ p.gen=(D:K)*b i ∧
      IsIntegral ℤ p.gen ∧ (∀ φ : K →+* ℂ,‖φ p.gen‖≤(2:ℝ)^B) := by
  obtain ⟨i,eq⟩ := primitive b degree D nz
  let z := (D:K)*b i
  let p := (IntermediateField.adjoin.powerBasis (IsIntegral.of_finite ℚ z)).map
    ((IntermediateField.equivOfEq eq).trans IntermediateField.topEquiv)
  have gen : p.gen=z := by rfl
  exact ⟨p,i,p.finrank.symm.trans degree,gen,gen ▸ integral i,fun φ => gen ▸ height φ i⟩
end CubicTernaryOrderGenerator
