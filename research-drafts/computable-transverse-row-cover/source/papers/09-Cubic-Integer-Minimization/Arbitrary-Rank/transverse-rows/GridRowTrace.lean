import CubicExplicitHeights
import Mathlib.Tactic

/-! A bounded integer relation from the projective height of a number-field normal.
The denominator and trace argument is the specialization of the arbitrary-rank
development's `CubicExplicitNorthcott`, `CubicExplicitTrace` and `CubicExplicitShort`
needed here. Keeping the imports small avoids the optimizer's machine development. -/

set_option autoImplicit false

noncomputable section

namespace GridRow

open NumberField Module Height
open EffectiveSubspace.Arithmetic.Roth.Subspace
open CubicMin.Explicit (place_le ratio_bound absolute_cancel absolute_eq)
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def intVec {s : ℕ} (z : Fin s → ℤ) : Fin s → K := fun i => z i

def Short {s : ℕ} (z : Fin s → ℤ) (cap : ℕ) : Prop :=
  ∃ a : Fin s → ℤ, a ≠ 0 ∧ (∀ i, |a i| ≤ (cap : ℤ)) ∧ a ⬝ᵥ z = 0

def traceLimit (degree dimension height : ℕ) : ℕ :=
  degree * ((3 ^ height) ^ dimension * 3 ^ height)

private theorem short_den {x : K} {b : ℕ} (h : logHeight₁ x ≤ b) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 3 ^ b ∧ IsIntegral ℤ ((D : K) * x) := by
  obtain ⟨D, hd, hh, hi⟩ := exists_nat_le_mulHeight₁ x
  refine ⟨D, Nat.pos_of_ne_zero hd, ?_, hi⟩
  rw [logHeight₁_eq_log_mulHeight₁] at h
  have hb : Real.log (D : ℝ) ≤ b :=
    (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)) hh).trans h
  have hs : (D : ℝ) ≤ (3 : ℝ) ^ b := by
    apply (Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)) (by positivity)).mp
    rw [Real.log_pow]
    exact hb.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      ((Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le))
  exact_mod_cast hs

private theorem common_den {s b : ℕ} {x : Fin s → K} (hh : ∀ i, logHeight₁ (x i) ≤ b) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (3 ^ b) ^ s ∧ ∀ i, IsIntegral ℤ ((N : K) * x i) := by
  choose d hd hc hi using fun i => short_den (hh i)
  refine ⟨∏ i, d i, Finset.prod_pos (fun i _ => hd i), ?_, ?_⟩
  · simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => Nat.zero_le (d i)) (fun i _ => hc i)
  intro i
  obtain ⟨c, he⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [he, Nat.cast_mul, mul_comm (d i : K), mul_assoc]
  exact (isIntegral_natCast _).mul (hi _)

private theorem trace_bound {N b : ℕ} {x : K} (hh : logHeight₁ x ≤ b)
    (hi : IsIntegral ℤ ((N : K) * x)) :
    ∃ a : ℤ, (a : ℚ) = Algebra.trace ℚ K (N * x) ∧
      |a| ≤ ((finrank ℚ K * (N * 3 ^ b) : ℕ) : ℤ) := by
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hi)
  refine ⟨a, ha, ?_⟩
  have he := congrArg (algebraMap ℚ ℂ) (show (a : ℚ) = _ from ha)
  rw [map_intCast, trace_eq_sum_embeddings] at he
  have hs : ‖(a : ℂ)‖ ≤ ∑ _ : K →ₐ[ℚ] ℂ, (N : ℝ) * 3 ^ b := by
    rw [he]
    apply (norm_sum_le ..).trans
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      ((InfinitePlace.le_iff_le x _).mp (place_le hh) σ.toRingHom) (Nat.cast_nonneg _)
  rw [Complex.norm_intCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, AlgHom.card] at hs
  exact_mod_cast hs

theorem trace_short {s degree b : ℕ} (hd : finrank ℚ K ≤ degree)
    {z : Fin s → ℤ} {y : Fin s → K} (hy : y ≠ 0) (he : y ⬝ᵥ intVec z = 0)
    (hh : affineHeight y ≤ b) : Short z (traceLimit degree s (degree * b)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  change y j ≠ 0 at hj
  let x : Fin s → K := fun i => y i / y j
  have hx (i : Fin s) : logHeight₁ (x i) ≤ (degree * b : ℕ) := by
    simp only [Nat.cast_mul]
    apply (ratio_bound y i j).trans
    rw [← absolute_cancel hy]
    have hn : 0 ≤ affineHeight y := by
      rw [absolute_eq hy]
      exact div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    exact mul_le_mul (Nat.cast_le.mpr hd) hh hn (Nat.cast_nonneg _)
  have hj' : x j = 1 := div_self hj
  have he' : x ⬝ᵥ intVec z = 0 := by
    unfold x dotProduct at *
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, he, zero_div]
  obtain ⟨N, hn, hN, hi⟩ := common_den hx
  choose a ha hb using fun i => trace_bound (hx i) (hi i)
  refine ⟨a, ?_, fun i => (hb i).trans (Int.ofNat_le.mpr
    (Nat.mul_le_mul hd (Nat.mul_le_mul_right _ hN))), ?_⟩
  · intro h
    have ht := ha j
    rw [h, Pi.zero_apply, Int.cast_zero, hj', mul_one, ← map_natCast (algebraMap ℚ K) N,
      Algebra.trace_algebraMap, nsmul_eq_mul] at ht
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
      (Nat.cast_ne_zero.mpr hn.ne')) ht.symm
  have ht : ∑ i, z i • ((N : K) * x i) = 0 := by
    rw [← mul_zero (N : K), ← he', dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [zsmul_eq_mul, intVec]; ring
  have ht' := congrArg (Algebra.trace ℚ K) ht
  simp only [map_sum, map_zsmul, ← ha, map_zero] at ht'
  simp only [zsmul_eq_mul, mul_comm (↑(z _) : ℚ)] at ht'
  unfold dotProduct
  exact_mod_cast ht'

end GridRow
