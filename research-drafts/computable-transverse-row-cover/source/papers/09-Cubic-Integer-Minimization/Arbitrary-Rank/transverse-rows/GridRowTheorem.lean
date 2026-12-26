import GridRowCover
import GridRowBudget

/-! The dyadic budget closes the row-cover hypothesis of the grid-to-height theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

noncomputable section

namespace GridRow

open NumberField Module
open EffectiveSubspace.Arithmetic.Roth.Subspace

variable {K : Type} [Field K] [NumberField K] [Normal ℚ K]

/-- At the explicitly bounded row family, no assumed arithmetic row cover remains. -/
theorem dyadic_row_input {n parameter degree formHeightCap discrCap : ℕ}
    (subspace : EffectiveSubspace.Statement)
    (embedding : K →+* ℂ) (u₀ w₀ : Fin n → K)
    (d a : Fin (n+1) → ℝ) (u : Fin n → ℝ)
    (hu : ∀ i, embedding (u₀ i) = (u i : ℂ))
    (hw : ∀ i, embedding (w₀ i) = ((a i.succ - u i * a 0 : ℝ) : ℂ))
    (independent : LinearIndependent ℚ d)
    (degree_le : finrank ℚ K ≤ degree)
    (form_bound : ∀ (σ : K ≃ₐ[ℚ] K) i, formHeight (σ ∘ frame u₀ w₀ i) ≤ (formHeightCap : ℝ))
    (disc_bound : Real.log |(discr K : ℝ)| ≤ (discrCap : ℝ))
    {δ : ℝ} (saving_le : 1 / ((parameter : ℝ) + 1) ≤ δ) :
    ∃ A, GridTube.RowInput d a u δ A := by
  refine GridTube.from_short_rows d a u δ (rows n (rowCap (n+2) degree parameter formHeightCap discrCap))
    (rows_transverse independent) ?_
  exact rows_of_subspace subspace embedding u₀ w₀ a u hu hw degree_le form_bound disc_bound
    (rowCap_small ..) (rowCap_large ..) saving_le

/-- An affine coefficient-height budget from integral multiples and archimedean house bounds. -/
theorem dyadic_row_input_of_house {n parameter degree C B discrCap : ℕ}
    (subspace : EffectiveSubspace.Statement)
    (embedding : K →+* ℂ) (u₀ w₀ : Fin n → K)
    (d a : Fin (n+1) → ℝ) (u : Fin n → ℝ)
    (hu : ∀ i, embedding (u₀ i) = (u i : ℂ))
    (hw : ∀ i, embedding (w₀ i) = ((a i.succ - u i * a 0 : ℝ) : ℂ))
    (independent : LinearIndependent ℚ d)
    (degree_le : finrank ℚ K ≤ degree)
    (hC : 1 ≤ C) (hB : 1 ≤ B)
    (integral_u : ∀ i, IsIntegral ℤ ((C : K) * u₀ i))
    (integral_w : ∀ i, IsIntegral ℤ ((C : K) * w₀ i))
    (house_u : ∀ (e : K →+* ℂ) i, ‖e (u₀ i)‖ ≤ (B : ℝ))
    (house_w : ∀ (e : K →+* ℂ) i, ‖e (w₀ i)‖ ≤ (B : ℝ))
    (disc_bound : Real.log |(discr K : ℝ)| ≤ (discrCap : ℝ))
    {δ : ℝ} (saving_le : 1 / ((parameter : ℝ) + 1) ≤ δ) :
    ∃ A, GridTube.RowInput d a u δ A :=
  dyadic_row_input subspace embedding u₀ w₀ d a u hu hw independent degree_le
    (frameHeight_of_house u₀ w₀ hC hB integral_u integral_w house_u house_w) disc_bound saving_le

/-- Shifted-point cutoff from the arithmetic budgets and the actual numerical theorem. -/
theorem dyadic_grid_bound {n parameter degree formHeightCap discrCap : ℕ}
    (subspace : EffectiveSubspace.Statement)
    (embedding : K →+* ℂ) (u₀ w₀ : Fin n → K)
    (d a : Fin (n+1) → ℝ) (u : Fin n → ℝ)
    (hu : ∀ i, embedding (u₀ i) = (u i : ℂ))
    (hw : ∀ i, embedding (w₀ i) = ((a i.succ - u i * a 0 : ℝ) : ℂ))
    (independent : LinearIndependent ℚ d)
    (degree_le : finrank ℚ K ≤ degree)
    (form_bound : ∀ (σ : K ≃ₐ[ℚ] K) i, formHeight (σ ∘ frame u₀ w₀ i) ≤ (formHeightCap : ℝ))
    (disc_bound : Real.log |(discr K : ℝ)| ≤ (discrCap : ℝ))
    (β δ D : ℝ) (saving_le : 1 / ((parameter : ℝ) + 1) ≤ δ)
    (hβ : 0 ≤ β) (hD : 1 ≤ D) (hE : 0 < β * n - 1 - δ)
    (direction : ∀ i : Fin n, d i.succ = u i * d 0)
    (hd : ∀ i, |d i| ≤ D) (ha : ∀ i, |a i| ≤ D) (huD : ∀ i, |u i| ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ) (z : Fin (n+1) → ℤ) (X : Fin (n+1) → ℝ) (B q : ℝ),
      1 ≤ h → 1 ≤ B → 1 ≤ q → (∀ i, (z i : ℝ) = h * X i) →
      (∀ i, |X i - (q * d i + a i)| ≤ B * q ^ (-β)) →
      q ≤ C * (h : ℝ) ^ (((n : ℝ) + 2 + δ) / (β * n - 1 - δ)) *
          B ^ ((n : ℝ) / (β * n - 1 - δ)) := by
  obtain ⟨A, input⟩ := dyadic_row_input subspace embedding u₀ w₀ d a u hu hw independent degree_le
    form_bound disc_bound saving_le
  exact GridTube.grid_bound d a u β δ A D hβ (lt_of_lt_of_le (by positivity) saving_le) hD hE
    direction hd ha huD input

#print axioms dyadic_row_input
#print axioms dyadic_row_input_of_house
#print axioms dyadic_grid_bound

end GridRow
