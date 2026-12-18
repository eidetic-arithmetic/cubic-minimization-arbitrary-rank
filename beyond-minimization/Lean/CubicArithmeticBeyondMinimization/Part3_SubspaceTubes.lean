import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import CubicArithmeticBeyondMinimization.ExternalHypotheses

/-!
# One-Shot Effective Shifted-Tube Cutoffs (Lean 4.36.0 + Mathlib v4.36.0)

Formalizes the core algebraic, linear-independence, Galois-frame invariance,
rpow-trigger, and hyperplane-to-cutoff theorems of Section 12 (`subspace_tubes.tex`)
resolving the concrete 7-coordinate critical obstruction `f_obs` (`r_d = 7`, exponents
`(4, 3)` / `(4, 3/2)`), arbitrary dependent norm blocks (`r_d ≥ 5`), and shifted
septic tubes (`r_d = 6`, exponents `(14/3, 10/3)` / `(14/3, 5/3)`) from
`EffectiveSubspace` (Alpöge–Anonymous–Claude Theorem #13) without Schanuel (`S`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AffineRays.SubspaceTubes

open scoped BigOperators

/-! ## 1. Exact shifted-tube exponents and sharpness boundary -/

def tubeMargin (rd : ℕ) (β : ℚ) : ℚ := β * ((rd : ℚ) - 1) - 1

def hExp (rd : ℕ) (β : ℚ) : ℚ := ((rd : ℚ) + 1) / tubeMargin rd β

def BExp (rd : ℕ) (β : ℚ) : ℚ := ((rd : ℚ) - 1) / tubeMargin rd β

def sublevelBExp (rd : ℕ) (β : ℚ) : ℚ := BExp rd β / 2

theorem sharpness_boundary_r3 : tubeMargin 3 (1 / 2) = 0 := by
  norm_num [tubeMargin]

theorem margin_pos_cubic_ge4 {rd : ℕ} (hr : 4 ≤ rd) : 0 < tubeMargin rd (1 / 2) := by
  have hq : (4 : ℚ) ≤ (rd : ℚ) := by exact_mod_cast hr
  unfold tubeMargin
  linarith

theorem cubic_r4_exponents :
    hExp 4 (1 / 2) = 10 ∧ BExp 4 (1 / 2) = 6 ∧ sublevelBExp 4 (1 / 2) = 3 := by
  norm_num [hExp, BExp, sublevelBExp, tubeMargin]

theorem dependent_block_min_exponents :
    hExp 5 (1 / 2) = 6 ∧ BExp 5 (1 / 2) = 4 ∧ sublevelBExp 5 (1 / 2) = 2 := by
  norm_num [hExp, BExp, sublevelBExp, tubeMargin]

theorem septic_exponents_14_3_10_3 :
    hExp 6 (1 / 2) = 14 / 3 ∧ BExp 6 (1 / 2) = 10 / 3 ∧ sublevelBExp 6 (1 / 2) = 5 / 3 := by
  norm_num [hExp, BExp, sublevelBExp, tubeMargin]

theorem f_obs_exponents_4_3 :
    hExp 7 (1 / 2) = 4 ∧ BExp 7 (1 / 2) = 3 ∧ sublevelBExp 7 (1 / 2) = 3 / 2 := by
  norm_num [hExp, BExp, sublevelBExp, tubeMargin]

theorem golay_11block_exponents :
    hExp 23 (1 / 2) = 12 / 5 ∧ BExp 23 (1 / 2) = 11 / 5 ∧ sublevelBExp 23 (1 / 2) = 11 / 10 := by
  norm_num [hExp, BExp, sublevelBExp, tubeMargin]

/-- The trivial-regime exponent `1 / (1 + β)` is strictly smaller than `BExp rd β`
whenever the margin `β * (rd - 1) - 1 > 0` and `rd ≥ 2`, `β > 0`. -/
theorem trivial_regime_strictly_dominated {rd : ℕ} {β : ℚ}
    (hr : 2 ≤ rd) (hβ : 0 < β) (hm : 0 < tubeMargin rd β) :
    1 / (1 + β) < BExp rd β := by
  have hq : (2 : ℚ) ≤ (rd : ℚ) := by exact_mod_cast hr
  have h1β : 0 < 1 + β := by linarith
  unfold BExp
  rw [div_lt_div_iff₀ h1β hm]
  unfold tubeMargin
  nlinarith

/-! ## 2. Homogenized shifted-tube linear forms and Galois-frame invariance -/

/-- The `rd + 1` homogenized linear forms on `Fin (rd + 1) → K`:
* Index `0`: `Z ↦ Z 0`
* Index `i` (`1 ≤ i < rd`): `Z ↦ Z i - d i * Z 0 - a i * Z rd`
* Index `rd`: `Z ↦ Z rd` -/
def tubeForm {K : Type*} [Ring K] {rd : ℕ} (d a : Fin rd → K)
    (k : Fin (rd + 1)) : Fin (rd + 1) → K :=
  fun j =>
    if hk0 : k.val = 0 then
      if j.val = 0 then 1 else 0
    else if hkrd : k.val = rd then
      if j.val = rd then 1 else 0
    else
      (if j = k then 1 else 0)
      - (if j.val = 0 then d ⟨k.val, by omega⟩ else 0)
      - (if j.val = rd then a ⟨k.val, by omega⟩ else 0)

/-- The `rd + 1` homogenized tube forms are always linearly independent over `K`. -/
theorem tubeFrame_linearIndependent {K : Type*} [Field K] {rd : ℕ} (hr : 1 ≤ rd)
    (d a : Fin rd → K) :
    LinearIndependent K (tubeForm d a) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hsum : ∀ j : Fin (rd + 1), ∑ m : Fin (rd + 1), g m * tubeForm d a m j = 0 := by
    intro j
    have h0 := congrFun hg j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
  have hrd0 : rd ≠ 0 := by omega
  -- First prove `g m = 0` for every interior index `1 ≤ m.val < rd`
  have hinterior : ∀ m : Fin (rd + 1), m.val ≠ 0 → m.val ≠ rd → g m = 0 := by
    intro m hm0 hmrd
    have hj := hsum m
    have hterm : ∀ i : Fin (rd + 1), g i * tubeForm d a i m = if i = m then g m else 0 := by
      intro i
      unfold tubeForm
      by_cases hi0 : i.val = 0
      · simp [hi0, hm0, show i ≠ m from fun h => hm0 (h ▸ hi0)]
      · by_cases hird : i.val = rd
        · simp [hird, hmrd, hrd0, show i ≠ m from fun h => hmrd (h ▸ hird)]
        · by_cases him : i = m
          · subst him
            simp [hi0, hird]
          · have hne : m ≠ i := Ne.symm him
            simp [hi0, hird, hm0, hmrd, him, hne]
    simp_rw [hterm] at hj
    simpa using hj
  by_cases hk0 : k.val = 0
  · -- Evaluate at `j = 0`, using that all interior terms vanish
    have hj := hsum ⟨0, by omega⟩
    have hterm : ∀ i : Fin (rd + 1),
        g i * tubeForm d a i ⟨0, by omega⟩ = if i = k then g k else 0 := by
      intro i
      by_cases hi0 : i.val = 0
      · have hik : i = k := Fin.ext (by omega)
        subst hik
        simp [tubeForm, hi0]
      · by_cases hird : i.val = rd
        · have hne : i ≠ k := fun h => hi0 (h ▸ hk0)
          simp [tubeForm, hird, hne, hrd0, hrd0.symm]
        · have hgi : g i = 0 := hinterior i hi0 hird
          have hne : i ≠ k := fun h => hi0 (h ▸ hk0)
          simp [hgi, hne]
    simp_rw [hterm] at hj
    simpa using hj
  · by_cases hkrd : k.val = rd
    · -- Evaluate at `j = rd`, using that all interior terms vanish
      have hj := hsum ⟨rd, by omega⟩
      have hterm : ∀ i : Fin (rd + 1),
          g i * tubeForm d a i ⟨rd, by omega⟩ = if i = k then g k else 0 := by
        intro i
        by_cases hi0 : i.val = 0
        · have hne : i ≠ k := fun h => hk0 (h ▸ hi0)
          simp [tubeForm, hi0, hne, hrd0]
        · by_cases hird : i.val = rd
          · have hik : i = k := Fin.ext (by omega)
            subst hik
            simp [tubeForm, hird, hrd0]
          · have hgi : g i = 0 := hinterior i hi0 hird
            have hne : i ≠ k := fun h => hird (h ▸ hkrd)
            simp [hgi, hne]
      simp_rw [hterm] at hj
      simpa using hj
    · exact hinterior k hk0 hkrd

/-- Applying a field automorphism `σ : K ≃ₐ[ℚ] K` preserves linear independence of the
homogenized tube frame. -/
theorem galoisFrame_linearIndependent {K : Type*} [Field K] [Algebra ℚ K] {rd : ℕ}
    (hr : 1 ≤ rd) (d a : Fin rd → K) (σ : K ≃ₐ[ℚ] K) :
    LinearIndependent K (fun k j => σ (tubeForm d a k j)) := by
  have hbase := tubeFrame_linearIndependent hr d a
  rw [Fintype.linearIndependent_iff] at hbase ⊢
  intro g hg k
  have hg' : ∑ i : Fin (rd + 1), σ.symm (g i) • tubeForm d a i = 0 := by
    ext j
    have h0 := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
    have h1 := congrArg σ.symm h0
    simp only [map_sum, map_mul, AlgEquiv.symm_apply_apply, map_zero] at h1
    exact h1
  have hsymm := hbase (fun i => σ.symm (g i)) hg' k
  have h2 := congrArg σ hsymm
  simpa using h2

/-- Galois-frame dot-product identity on rational vectors `Z : Fin (rd + 1) → ℚ`:
every Galois conjugate frame evaluates to the Galois conjugate of the base dot product,
so its archimedean absolute value at the conjugate place equals the base real absolute value. -/
theorem galoisFrame_eval_on_rat {K : Type*} [Field K] [Algebra ℚ K] {rd : ℕ}
    (d a : Fin rd → K) (σ : K ≃ₐ[ℚ] K) (k : Fin (rd + 1)) (Z : Fin (rd + 1) → ℚ) :
    (∑ j : Fin (rd + 1), σ (tubeForm d a k j) * algebraMap ℚ K (Z j))
      = σ (∑ j : Fin (rd + 1), tubeForm d a k j * algebraMap ℚ K (Z j)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, AlgEquiv.commutes]

/-! ## 3. Exact `Real.rpow` trigger inequality and one-shot hyperplane cutoff -/

/-- Exact real-power algebra converting the trigger lower bound on `q` into the
`EffectiveSubspace` product inequality at tolerance `δ`. -/
theorem subspace_trigger_rpow {rd : ℕ} {β δ q h B C₂ C₃ : ℝ}
    (hq : 0 < q) (hh : 0 < h) (hC₃ : 0 < C₃)
    (htrig : C₂ * C₃ ^ ((rd : ℝ) + 1 + δ) * h ^ ((rd : ℝ) + 1 + δ) * B ^ ((rd : ℝ) - 1)
             ≤ q ^ (β * ((rd : ℝ) - 1) - 1 - δ)) :
    C₂ * B ^ ((rd : ℝ) - 1) * q ^ (-(rd : ℝ) - β * ((rd : ℝ) - 1))
      ≤ (C₃ * h * q) ^ (-((rd : ℝ) + 1 + δ)) := by
  have hChq : 0 < C₃ * h * q := by positivity
  rw [Real.rpow_neg hChq.le, Real.mul_rpow (by positivity) hq.le,
      Real.mul_rpow hC₃.le hh.le, ← one_div, le_div_iff₀ (by positivity)]
  calc
    C₂ * B ^ ((rd : ℝ) - 1) * q ^ (-(rd : ℝ) - β * ((rd : ℝ) - 1)) *
        (C₃ ^ ((rd : ℝ) + 1 + δ) * h ^ ((rd : ℝ) + 1 + δ) * q ^ ((rd : ℝ) + 1 + δ))
      = (C₂ * C₃ ^ ((rd : ℝ) + 1 + δ) * h ^ ((rd : ℝ) + 1 + δ) * B ^ ((rd : ℝ) - 1)) *
          (q ^ (-(rd : ℝ) - β * ((rd : ℝ) - 1)) * q ^ ((rd : ℝ) + 1 + δ)) := by ring
    _ = (C₂ * C₃ ^ ((rd : ℝ) + 1 + δ) * h ^ ((rd : ℝ) + 1 + δ) * B ^ ((rd : ℝ) - 1)) *
          q ^ (-(β * ((rd : ℝ) - 1) - 1 - δ)) := by
        rw [← Real.rpow_add hq]
        congr 2
        ring
    _ ≤ q ^ (β * ((rd : ℝ) - 1) - 1 - δ) * q ^ (-(β * ((rd : ℝ) - 1) - 1 - δ)) := by
        gcongr
    _ = 1 := by
        rw [← Real.rpow_add hq]
        simp

/-- **Sharp One-Shot Hyperplane Cutoff (retaining `q^(-β)` for exponent `1 / (1 + β)`):**
Once `EffectiveSubspace` yields a rational affine relation `∑ i, ℓ i * X i = c0` with
Liouville lower bound `0 < cL ≤ |∑ i, ℓ i * d i|`, any tube point with
`|X i - q * d i - a i| ≤ B * q ^ (-β)` (`q ≥ 1`, `β ≥ 0`, `B ≥ 0`) immediately obeys the
sharp bound `q ≤ max (2 * |(∑ ℓ_i a_i) - c0| / cL) ((2 * (∑ |ℓ_i|) * B / cL) ^ (1 / (1 + β)))`,
strictly dominated by `B ^ BExp` via `trivial_regime_strictly_dominated`. -/
theorem one_shot_hyperplane_cutoff {rd : ℕ} {X d a ℓ : Fin rd → ℝ}
    {c0 q B β cL : ℝ}
    (hq : 1 ≤ q) (hβ : 0 ≤ β) (hB : 0 ≤ B) (hcL : 0 < cL)
    (htube : ∀ i : Fin rd, |X i - (q * d i + a i)| ≤ B * q ^ (-β))
    (hhyp : (∑ i : Fin rd, ℓ i * X i) = c0)
    (hliouv : cL ≤ |∑ i : Fin rd, ℓ i * d i|) :
    q ≤ max (2 * |(∑ i : Fin rd, ℓ i * a i) - c0| / cL)
            ((2 * (∑ i : Fin rd, |ℓ i|) * B / cL) ^ (1 / (1 + β))) := by
  have hqpos : 0 < q := by linarith
  have hident :
      q * (∑ i : Fin rd, ℓ i * d i)
        = -((∑ i : Fin rd, ℓ i * a i) - c0)
          - ∑ i : Fin rd, ℓ i * (X i - (q * d i + a i)) := by
    have hsplit :
        ∑ i : Fin rd, ℓ i * (X i - (q * d i + a i))
          = (∑ i : Fin rd, ℓ i * X i) - q * (∑ i : Fin rd, ℓ i * d i)
            - (∑ i : Fin rd, ℓ i * a i) := by
      rw [Finset.mul_sum]
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  have habs :
      q * cL ≤ |(∑ i : Fin rd, ℓ i * a i) - c0| + (∑ i : Fin rd, |ℓ i|) * B * q ^ (-β) := by
    calc
      q * cL ≤ q * |∑ i : Fin rd, ℓ i * d i| := by gcongr
      _ = |q * (∑ i : Fin rd, ℓ i * d i)| := by
          rw [abs_mul, abs_of_pos hqpos]
      _ = |-((∑ i : Fin rd, ℓ i * a i) - c0)
            - ∑ i : Fin rd, ℓ i * (X i - (q * d i + a i))| := by
          rw [hident]
      _ ≤ |-((∑ i : Fin rd, ℓ i * a i) - c0)|
            + |∑ i : Fin rd, ℓ i * (X i - (q * d i + a i))| := by
          simpa [sub_eq_add_neg, abs_neg] using
            abs_add_le (-((∑ i : Fin rd, ℓ i * a i) - c0))
                       (-(∑ i : Fin rd, ℓ i * (X i - (q * d i + a i))))
      _ = |(∑ i : Fin rd, ℓ i * a i) - c0|
            + |∑ i : Fin rd, ℓ i * (X i - (q * d i + a i))| := by
          rw [abs_neg]
      _ ≤ |(∑ i : Fin rd, ℓ i * a i) - c0|
            + ∑ i : Fin rd, |ℓ i * (X i - (q * d i + a i))| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ |(∑ i : Fin rd, ℓ i * a i) - c0|
            + ∑ i : Fin rd, |ℓ i| * (B * q ^ (-β)) := by
          gcongr with i _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (htube i) (abs_nonneg _)
      _ = |(∑ i : Fin rd, ℓ i * a i) - c0| + (∑ i : Fin rd, |ℓ i|) * B * q ^ (-β) := by
          rw [← Finset.sum_mul, mul_assoc]
  -- Split between the two summands: either `q * cL / 2 ≤ A0` or `q * cL / 2 ≤ L1 * B * q^(-β)`.
  by_cases hcase : q * cL / 2 ≤ |(∑ i : Fin rd, ℓ i * a i) - c0|
  · apply le_max_of_le_left
    rw [le_div_iff₀ hcL]
    linarith
  · apply le_max_of_le_right
    have h2 : q * cL / 2 ≤ (∑ i : Fin rd, |ℓ i|) * B * q ^ (-β) := by linarith
    have h1b_pos : 0 < 1 + β := by linarith
    have hq_pow : q ^ (1 + β) ≤ 2 * (∑ i : Fin rd, |ℓ i|) * B / cL := by
      have hmul : q * q ^ β * cL ≤ 2 * (∑ i : Fin rd, |ℓ i|) * B := by
        have hqb_pos : 0 < q ^ β := Real.rpow_pos_of_pos hqpos β
        have h3 : q * cL * q ^ β ≤ 2 * (∑ i : Fin rd, |ℓ i|) * B * (q ^ (-β) * q ^ β) := by
          have : q * cL ≤ 2 * ((∑ i : Fin rd, |ℓ i|) * B * q ^ (-β)) := by linarith
          nlinarith
        have hinv : q ^ (-β) * q ^ β = 1 := by
          rw [← Real.rpow_add hqpos, neg_add_cancel, Real.rpow_zero]
        rw [hinv, mul_one] at h3
        linarith
      have hq1b : q ^ (1 + β) = q * q ^ β := by
        rw [Real.rpow_add hqpos, Real.rpow_one]
      rw [hq1b, le_div_iff₀ hcL]
      exact hmul
    have hrhs_nonneg : 0 ≤ 2 * (∑ i : Fin rd, |ℓ i|) * B / cL := by
      have hL : 0 ≤ ∑ i : Fin rd, |ℓ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      positivity
    calc q = (q ^ (1 + β)) ^ (1 / (1 + β)) := by
            rw [← Real.rpow_mul hqpos.le, mul_one_div_cancel (ne_of_gt h1b_pos), Real.rpow_one]
      _ ≤ (2 * (∑ i : Fin rd, |ℓ i|) * B / cL) ^ (1 / (1 + β)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hqpos.le _) hq_pow (by positivity)

/-- **Theorem 9.4 (End-to-End Shifted-Tube Effective Last Height from `EffectiveSubspaceHyperplane`):**
Composing `subspace_trigger_rpow`, `EffectiveSubspaceHyperplane`, and the sharp
`one_shot_hyperplane_cutoff` yields a uniform computable upper bound on `q` in terms of
`h^((rd+1)/(E-δ)) * B^((rd-1)/(E-δ))` and `B^(1/(1+β))`, with zero Noetherian descent
and zero Schanuel hypothesis. -/
theorem shifted_tube_effective_last_height
    {rd : ℕ} (hrd : 2 ≤ rd) (d a : Fin rd → ℝ) (β : ℚ) (δ C2 : ℝ)
    (hβ : 0 ≤ (β : ℝ))
    (hmargin : 0 < (β : ℝ) * ((rd : ℝ) - 1) - 1 - δ)
    (hC2 : 0 < C2)
    (hSub : CubicBeyondMinimization.ExternalHypotheses.EffectiveSubspaceHyperplane rd d a β δ) :
    ∃ (C_sub C_exc C_lin : ℝ), 0 < C_sub ∧ 0 < C_exc ∧ 0 < C_lin ∧
      ∀ (q h B : ℝ) (X : Fin rd → ℝ),
        1 ≤ h → 1 ≤ B → 1 ≤ q →
        (∀ i : Fin rd, |X i - (q * d i + a i)| ≤ B * q ^ (-(β : ℝ))) →
        q ≤ max C_exc
              (max (C_sub * h ^ (((rd : ℝ) + 1) / ((β : ℝ) * ((rd : ℝ) - 1) - 1 - δ)) *
                            B ^ (((rd : ℝ) - 1) / ((β : ℝ) * ((rd : ℝ) - 1) - 1 - δ)))
                   (C_lin * B ^ (1 / (1 + (β : ℝ))))) := by
  obtain ⟨C_exc, cL, H_ell, hCexc, hcL, hHell, hES⟩ := hSub C2 hC2
  let E := (β : ℝ) * ((rd : ℝ) - 1) - 1 - δ
  have hE : 0 < E := hmargin
  let C_sub : ℝ := (1 / C2) ^ (1 / E)
  have hCsub : 0 < C_sub := Real.rpow_pos_of_pos (div_pos one_pos hC2) _
  let C_lin : ℝ := max (2 * H_ell / cL) ((2 * H_ell / cL) ^ (1 / (1 + (β : ℝ))))
  have hClin : 0 < C_lin := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_sub, C_exc, C_lin, hCsub, hCexc, hClin, ?_⟩
  intro q h B X hh hB hq htube
  have hqpos : 0 < q := by linarith
  have hhpos : 0 < h := by linarith
  have hBpos : 0 < B := by linarith
  -- Compare `q` against the Subspace trigger threshold:
  by_cases htrig : C_sub * h ^ (((rd : ℝ) + 1) / E) * B ^ (((rd : ℝ) - 1) / E) ≤ q
  · -- Above the threshold, `subspace_trigger_rpow` triggers `EffectiveSubspaceHyperplane`!
    have hprod_le : h ^ (rd + 1) * B ^ (rd - 1) * q ^ (-((β : ℝ) * ((rd : ℝ) - 1) - 1)) ≤
        C2 * q ^ (-δ) := by
      have hqE : (1 / C2) * h ^ ((rd : ℝ) + 1) * B ^ ((rd : ℝ) - 1) ≤ q ^ E := by
        have hpow := Real.rpow_le_rpow (by positivity) htrig (le_of_lt hE)
        rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)] at hpow
        have hc1 : C_sub ^ E = 1 / C2 := by
          dsimp [C_sub]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hE), Real.rpow_one]
        have hh1 : (h ^ (((rd : ℝ) + 1) / E)) ^ E = h ^ ((rd : ℝ) + 1) := by
          rw [← Real.rpow_mul hhpos.le, div_mul_cancel₀ _ (ne_of_gt hE)]
        have hB1 : (B ^ (((rd : ℝ) - 1) / E)) ^ E = B ^ ((rd : ℝ) - 1) := by
          rw [← Real.rpow_mul hBpos.le, div_mul_cancel₀ _ (ne_of_gt hE)]
        rw [hc1, hh1, hB1] at hpow
        exact hpow
      have hmulC2 : h ^ ((rd : ℝ) + 1) * B ^ ((rd : ℝ) - 1) ≤ C2 * q ^ E := by
        have := mul_le_mul_of_nonneg_left hqE (le_of_lt hC2)
        have hsimp : C2 * (1 / C2 * h ^ ((rd : ℝ) + 1) * B ^ ((rd : ℝ) - 1)) =
            h ^ ((rd : ℝ) + 1) * B ^ ((rd : ℝ) - 1) := by
          field_simp [ne_of_gt hC2]
        linarith
      have hhr : h ^ (rd + 1) = h ^ ((rd : ℝ) + 1) := by
        rw [← Real.rpow_natCast h (rd + 1)]; push_cast; rfl
      have hBr : B ^ (rd - 1) ≤ B ^ ((rd : ℝ) - 1) := by
        rw [← Real.rpow_natCast B (rd - 1)]
        apply Real.rpow_le_rpow_of_exponent_le hB
        rw [Nat.cast_sub (by omega : 1 ≤ rd)]
        simp
      have hLHS : h ^ (rd + 1) * B ^ (rd - 1) ≤ C2 * q ^ E := by
        calc h ^ (rd + 1) * B ^ (rd - 1)
            ≤ h ^ ((rd : ℝ) + 1) * B ^ ((rd : ℝ) - 1) := by
              rw [hhr]; exact mul_le_mul_of_nonneg_left hBr (by positivity)
          _ ≤ C2 * q ^ E := hmulC2
      have hqp : 0 < q ^ (-((β : ℝ) * ((rd : ℝ) - 1) - 1)) := Real.rpow_pos_of_pos hqpos _
      calc h ^ (rd + 1) * B ^ (rd - 1) * q ^ (-((β : ℝ) * ((rd : ℝ) - 1) - 1))
          ≤ C2 * q ^ E * q ^ (-((β : ℝ) * ((rd : ℝ) - 1) - 1)) :=
            mul_le_mul_of_nonneg_right hLHS hqp.le
        _ = C2 * (q ^ E * q ^ (-((β : ℝ) * ((rd : ℝ) - 1) - 1))) := by ring
        _ = C2 * q ^ (-δ) := by
            rw [← Real.rpow_add hqpos]
            congr 2; dsimp [E]; ring
    rcases hES q h B X hh hB hq htube hprod_le with hqexc | ⟨ℓ, c0, hhyp, hliouv, hL1, hA0⟩
    · exact le_max_of_le_left hqexc
    · have hcut := one_shot_hyperplane_cutoff hq hβ (by linarith) hcL htube hhyp hliouv
      apply le_max_of_le_right
      apply le_max_of_le_right
      have h1 : 2 * |(∑ i : Fin rd, ℓ i * a i) - c0| / cL ≤ C_lin * B ^ (1 / (1 + (β : ℝ))) := by
        have hstep1 : 2 * |(∑ i : Fin rd, ℓ i * a i) - c0| / cL ≤ 2 * H_ell / cL := by gcongr
        have hstep2 : 2 * H_ell / cL ≤ C_lin := le_max_left _ _
        have hBpow : 1 ≤ B ^ (1 / (1 + (β : ℝ))) := Real.one_le_rpow hB (by positivity)
        calc 2 * |(∑ i : Fin rd, ℓ i * a i) - c0| / cL ≤ C_lin := le_trans hstep1 hstep2
          _ = C_lin * 1 := (mul_one _).symm
          _ ≤ C_lin * B ^ (1 / (1 + (β : ℝ))) := mul_le_mul_of_nonneg_left hBpow hClin.le
      have h2 : (2 * (∑ i : Fin rd, |ℓ i|) * B / cL) ^ (1 / (1 + (β : ℝ))) ≤
          C_lin * B ^ (1 / (1 + (β : ℝ))) := by
        have hL1_nonneg : 0 ≤ ∑ i : Fin rd, |ℓ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
        have hbase : 2 * (∑ i : Fin rd, |ℓ i|) * B / cL ≤ (2 * H_ell / cL) * B := by
          have : 2 * (∑ i : Fin rd, |ℓ i|) * B / cL = (2 * (∑ i : Fin rd, |ℓ i|) / cL) * B := by ring
          rw [this]; gcongr
        have hpow1 : (2 * (∑ i : Fin rd, |ℓ i|) * B / cL) ^ (1 / (1 + (β : ℝ))) ≤
            ((2 * H_ell / cL) * B) ^ (1 / (1 + (β : ℝ))) :=
          Real.rpow_le_rpow (by positivity) hbase (by positivity)
        rw [Real.mul_rpow (by positivity) (by positivity)] at hpow1
        have hC2' : (2 * H_ell / cL) ^ (1 / (1 + (β : ℝ))) ≤ C_lin := le_max_right _ _
        exact le_trans hpow1 (mul_le_mul_of_nonneg_right hC2' (by positivity))
      exact le_trans hcut (max_le h1 h2)
  · apply le_max_of_le_right
    apply le_max_of_le_left
    exact le_of_not_ge htrig

end AffineRays.SubspaceTubes
