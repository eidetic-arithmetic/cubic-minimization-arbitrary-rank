import GridRowFrames

/-! A common denominator and an archimedean coefficient bound certify the
affine coefficient height used by the numerical Subspace Theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

noncomputable section

namespace GridRow

open NumberField Module Height
open EffectiveSubspace.Arithmetic.Roth.Subspace
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private theorem finite_integral (v : FinitePlace K) {x : K} (h : IsIntegral ℤ x) : v x ≤ 1 := by
  let integer : 𝓞 K := ⟨x, h⟩
  rw [← v.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal integer

/-- The affine height of a coefficient row is at most the log of the
common denominator times the archimedean coefficient bound. -/
theorem formHeight_le_log {s C B : ℕ} {f : Fin s → K} (hC : 1 ≤ C) (hB : 1 ≤ B)
    (integral : ∀ i, IsIntegral ℤ ((C : K) * f i))
    (arch : ∀ (w : InfinitePlace K) i, w (f i) ≤ (B : ℝ)) :
    formHeight f ≤ Real.log ((C : ℝ) * B) := by
  let x : Fin (s+1) → K := Fin.cons 1 f
  let y : Fin (s+1) → K := (C : K) • x
  have hx : x ≠ 0 := fun he => one_ne_zero (α := K) (congrFun he 0)
  have hc : (C : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hy : y ≠ 0 := smul_ne_zero hc hx
  have fint (i : Fin (s+1)) : IsIntegral ℤ (y i) := by
    induction i using Fin.cases with
    | zero => simpa [y, x] using isIntegral_natCast (R := ℤ) (B := K) C
    | succ i => exact integral i
  have hfinite (v : FinitePlace K) : (⨆ i, v (y i)) ≤ 1 :=
    ciSup_le fun i => finite_integral v (fint i)
  have hFin (v : FinitePlace K) : (0 : ℝ) ≤ (⨆ i, v (y i)) :=
    Finite.le_ciSup_of_le 0 (apply_nonneg v _)
  have hfprod : (∏ᶠ v : FinitePlace K, ⨆ i, v (y i)) ≤ 1 := by
    rw [finprod_def]
    split
    · exact Finset.prod_le_one₀ (fun v _ => hFin v) (fun v _ => hfinite v)
    · exact le_rfl
  have hArch (w : InfinitePlace K) : (⨆ i, w (y i)) ≤ (C : ℝ) * B := by
    apply ciSup_le
    intro i
    have h (i : Fin (s+1)) : w (y i) = (C : ℝ) * w (x i) := by
      simp only [y, Pi.smul_apply, smul_eq_mul, map_mul, InfinitePlace.map_natCast]
    rw [h]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    induction i using Fin.cases with
    | zero => simpa [x] using (Nat.one_le_cast.mpr hB : (1 : ℝ) ≤ B)
    | succ i => exact arch w i
  have hArchNonneg (w : InfinitePlace K) : (0 : ℝ) ≤ (⨆ i, w (y i)) :=
    Finite.le_ciSup_of_le 0 (apply_nonneg w _)
  have hA := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun w _ => pow_nonneg (hArchNonneg w) w.mult)
    (fun w _ => pow_le_pow_left₀ (hArchNonneg w) (hArch w) w.mult)
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at hA
  have hMul : mulHeight y ≤ ((C : ℝ) * B) ^ finrank ℚ K := by
    rw [NumberField.mulHeight_eq hy]
    exact (mul_le_of_le_one_right (Finset.prod_nonneg fun w _ => pow_nonneg (hArchNonneg w) _)
      hfprod).trans hA
  rw [formHeight, CubicMin.Explicit.absolute_eq hx, ← logHeight_smul_eq_logHeight x hc]
  have hd : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr finrank_pos
  apply (div_le_iff₀ hd).mpr
  have hl := Real.log_le_log (mulHeight_pos y) hMul
  rw [Real.log_pow] at hl
  simpa only [logHeight, y, mul_comm (↑(finrank ℚ K) : ℝ)] using hl

/-- The integer base-two logarithmic budget agrees with the exact arithmetic certificate. -/
theorem formHeight_le_clog {s C B : ℕ} {f : Fin s → K} (hC : 1 ≤ C) (hB : 1 ≤ B)
    (integral : ∀ i, IsIntegral ℤ ((C : K) * f i))
    (arch : ∀ (w : InfinitePlace K) i, w (f i) ≤ (B : ℝ)) :
    formHeight f ≤ (Nat.clog 2 (C * B) : ℝ) := by
  apply (formHeight_le_log hC hB integral arch).trans
  have hpow : ((C : ℝ) * B) ≤ (2 : ℝ) ^ Nat.clog 2 (C * B) := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) (C*B))
  have hpos : 0 < ((C : ℝ) * B) := by positivity
  apply (Real.log_le_log hpos hpow).trans
  rw [Real.log_pow]
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

#print axioms formHeight_le_clog

end GridRow
