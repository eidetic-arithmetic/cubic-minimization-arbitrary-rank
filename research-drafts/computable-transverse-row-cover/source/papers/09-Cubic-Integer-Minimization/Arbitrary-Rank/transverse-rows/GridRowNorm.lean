import GridRowTrace
import Mathlib.RingTheory.Norm.Transitivity

/-! The norm product supplies the uniform transverse separation over the
original coefficient field. The degree here is the degree of that field. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

noncomputable section

namespace GridRow

open NumberField Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- The output is the reciprocal bound with denominators cleared. Each
nonchosen embedding contributes one factor, including both complex conjugates. -/
theorem norm_separation {C : ℕ} {B : ℝ} {x : K} (hC : 1 ≤ C) (hx : x ≠ 0)
    (integral : IsIntegral ℤ ((C : K) * x))
    (house : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ B) (chosen : K →ₐ[ℚ] ℂ) :
    1 ≤ ‖chosen x‖ * (C : ℝ) ^ finrank ℚ K * B ^ (finrank ℚ K - 1) := by
  let y := (C : K) * x
  have hy : y ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hx
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ integral)
  change (a : ℚ) = Algebra.norm ℚ y at ha
  have ha0 : a ≠ 0 := by
    intro h
    exact (Algebra.norm_ne_zero_iff.mpr hy : Algebra.norm ℚ y ≠ 0) (ha.symm.trans (by simp [h]))
  have hOne : 1 ≤ ‖(a : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs ha0
  have hEmb : (a : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ y := by
    have ht := congrArg (algebraMap ℚ ℂ) ha
    rwa [map_intCast, Algebra.norm_eq_prod_embeddings ℚ ℂ y] at ht
  have hb (σ : K →ₐ[ℚ] ℂ) : ‖σ y‖ ≤ (C : ℝ) * B := by
    rw [show y = (C : K) * x from rfl, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (house σ) (Nat.cast_nonneg _)
  let rest := (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).erase chosen
  have hc : rest.card = finrank ℚ K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ chosen), Finset.card_univ, AlgHom.card]
  have hProduct : (∏ σ ∈ rest, ‖σ y‖) ≤ ((C : ℝ) * B) ^ (finrank ℚ K - 1) := by
    rw [← hc, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => hb σ)
  have hcalc : 1 ≤ ‖chosen y‖ * ((C : ℝ) * B) ^ (finrank ℚ K - 1) := by
    apply hOne.trans
    rw [hEmb, norm_prod, ← Finset.mul_prod_erase Finset.univ (fun σ : K →ₐ[ℚ] ℂ => ‖σ y‖)
      (Finset.mem_univ chosen)]
    exact mul_le_mul_of_nonneg_left hProduct (norm_nonneg _)
  have hh : (finrank ℚ K - 1) + 1 = finrank ℚ K := Nat.sub_add_cancel finrank_pos
  have he : ‖chosen y‖ * ((C : ℝ) * B) ^ (finrank ℚ K - 1) =
      ‖chosen x‖ * (C : ℝ) ^ finrank ℚ K * B ^ (finrank ℚ K - 1) := by
    rw [show y = (C : K) * x from rfl, map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_pow]
    have hpow : (C : ℝ) ^ finrank ℚ K = (C : ℝ) ^ (finrank ℚ K - 1) * C := by
      rw [← pow_succ, hh]
    rw [hpow]
    ring
  exact hcalc.trans_eq he

#print axioms norm_separation

end GridRow
