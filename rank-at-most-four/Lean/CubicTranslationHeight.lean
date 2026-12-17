import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CubicTranslationHeight

abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
abbrev Vec := Fin 3 → ℤ

theorem det_bound (A : Mat) {H : ℤ} (hH : 0 ≤ H) (h : ∀ i j, |A i j| ≤ H) :
    |A.det| ≤ 6 * H^3 := by
  have term (i j k : Fin 3) : |A 0 i * A 1 j * A 2 k| ≤ H^3 := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (H*H)*H := mul_le_mul (mul_le_mul (h 0 i) (h 1 j) (abs_nonneg _) hH)
        (h 2 k) (abs_nonneg _) (mul_nonneg hH hH)
      _ = _ := by ring
  have h₁ := abs_le.mp (term 0 1 2)
  have h₂ := abs_le.mp (term 0 2 1)
  have h₃ := abs_le.mp (term 1 0 2)
  have h₄ := abs_le.mp (term 1 2 0)
  have h₅ := abs_le.mp (term 2 0 1)
  have h₆ := abs_le.mp (term 2 1 0)
  rw [Matrix.det_fin_three,abs_le]
  constructor <;> linarith

/-- After an invertible three-row minor is selected in the six coefficient
equations, the numerator and common denominator of the shift have linear bit size. -/
theorem bounded_translation (A : Mat) (b : Vec) {H : ℤ} (hH : 0 ≤ H)
    (ha : ∀ i j, |A i j| ≤ H) (hb : ∀ i, |b i| ≤ H) (hn : A.det ≠ 0) :
    ∃ d : ℤ, ∃ q : Vec, d ≠ 0 ∧ |d| ≤ 6*H^3 ∧ (∀ i, |q i| ≤ 6*H^3) ∧
      A.mulVec q = d • b := by
  refine ⟨A.det,A.cramer b,hn,det_bound A hH ha,?_,Matrix.mulVec_cramer A b⟩
  intro i
  rw [Matrix.cramer_apply]
  apply det_bound _ hH
  intro k j
  rw [Matrix.updateCol_apply]
  split
  · exact hb k
  · exact ha k j

end CubicTranslationHeight
