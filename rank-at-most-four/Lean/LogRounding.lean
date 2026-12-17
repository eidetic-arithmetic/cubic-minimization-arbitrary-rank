import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-!
# Integer rounding of logarithmic scaling directions

The rounding operator in this file is explicitly `round` applied to real
coordinates. No covering-radius oracle or transference theorem is assumed.
The existence theorem requires the desired logarithmic displacement to belong
to the real span of the given unit-log vectors. The passage from these vectors
to an arithmetic unit action, and preservation of a lattice coset, are separate
obligations: this file proves the analytic rounding and exponentiation step.
-/

noncomputable section

open scoped BigOperators

namespace CubicLattice

section FiniteFamily

variable {ι E : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nearest-integer rounding, with the tie convention supplied by Mathlib. -/
def roundedCoefficients (a : ι → ℝ) : ι → ℤ := fun i => round (a i)

/-- A real combination of the logarithmic generator vectors. -/
def realCombination (b : ι → E) (a : ι → ℝ) : E := ∑ i, a i • b i

/-- The integer-generated point corresponding to an exponent vector. -/
def integerCombination (b : ι → E) (n : ι → ℤ) : E :=
  ∑ i, (n i : ℝ) • b i

/-- A covering bound obtained by rounding the coefficients in this family. -/
def roundingRadius (b : ι → E) : ℝ := (∑ i, ‖b i‖) / 2

/-- The sharper bound seen by one real linear observation. -/
def observableRoundingRadius (b : ι → E) (ℓ : E →ₗ[ℝ] ℝ) : ℝ :=
  (∑ i, |ℓ (b i)|) / 2

omit [Fintype ι] in
theorem coefficient_rounding_error (a : ι → ℝ) (i : ι) :
    |a i - (roundedCoefficients a i : ℝ)| ≤ 1 / 2 :=
  abs_sub_round (a i)

omit [Fintype ι] in
/-- Rounding costs at most one half in each exponent coordinate. -/
theorem rounded_coefficient_size (a : ι → ℝ) (i : ι) :
    |(roundedCoefficients a i : ℝ)| ≤ |a i| + 1 / 2 := by
  calc
    |(roundedCoefficients a i : ℝ)| =
        |a i - (a i - (roundedCoefficients a i : ℝ))| := by congr 1; ring
    _ ≤ |a i| + |a i - (roundedCoefficients a i : ℝ)| := abs_sub _ _
    _ ≤ |a i| + 1 / 2 := add_le_add_left (coefficient_rounding_error a i) _

omit [Fintype ι] in
/-- For an affine logarithmic target, the rounded integer exponents grow at
most linearly in `|log T|`, with explicit coefficients. -/
theorem rounded_affine_log_coefficient_size (a c : ι → ℝ) (T : ℝ) (i : ι) :
    |(roundedCoefficients (fun j => a j * Real.log T + c j) i : ℝ)| ≤
      |a i| * |Real.log T| + |c i| + 1 / 2 := by
  refine (rounded_coefficient_size _ i).trans ?_
  gcongr
  exact (abs_add _ _).trans_eq (by rw [abs_mul])

omit [NormedSpace ℝ E] in
theorem roundingRadius_nonneg (b : ι → E) : 0 ≤ roundingRadius b := by
  unfold roundingRadius
  positivity

theorem observableRoundingRadius_nonneg (b : ι → E) (ℓ : E →ₗ[ℝ] ℝ) :
    0 ≤ observableRoundingRadius b ℓ := by
  unfold observableRoundingRadius
  positivity

theorem combination_sub_eq (b : ι → E) (a : ι → ℝ) (n : ι → ℤ) :
    realCombination b a - integerCombination b n =
      ∑ i, (a i - (n i : ℝ)) • b i := by
  simp only [realCombination, integerCombination, sub_smul, Finset.sum_sub_distrib]

/-- The norm error is bounded by half the sum of the lengths of the generators. -/
theorem norm_rounding_error (b : ι → E) (a : ι → ℝ) :
    ‖realCombination b a - integerCombination b (roundedCoefficients a)‖ ≤
      roundingRadius b := by
  rw [combination_sub_eq]
  calc
    ‖∑ i, (a i - (roundedCoefficients a i : ℝ)) • b i‖
        ≤ ∑ i, ‖(a i - (roundedCoefficients a i : ℝ)) • b i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, (1 / 2 : ℝ) * ‖b i‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (coefficient_rounding_error a i) (norm_nonneg _)
    _ = roundingRadius b := by
      rw [← Finset.mul_sum]
      unfold roundingRadius
      ring

/-- The same rounded coefficients work simultaneously for every linear observation. -/
theorem observable_rounding_error (b : ι → E) (a : ι → ℝ) (ℓ : E →ₗ[ℝ] ℝ) :
    |ℓ (realCombination b a - integerCombination b (roundedCoefficients a))| ≤
      observableRoundingRadius b ℓ := by
  rw [combination_sub_eq, map_sum]
  simp only [map_smul, smul_eq_mul]
  calc
    |∑ i, (a i - (roundedCoefficients a i : ℝ)) * ℓ (b i)|
        ≤ ∑ i, |(a i - (roundedCoefficients a i : ℝ)) * ℓ (b i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (1 / 2 : ℝ) * |ℓ (b i)| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (coefficient_rounding_error a i) (abs_nonneg _)
    _ = observableRoundingRadius b ℓ := by
      rw [← Finset.mul_sum]
      unfold observableRoundingRadius
      ring

/-- Rounding needs only membership in the real span. Independence is not assumed. -/
theorem exists_integer_rounding (b : ι → E) (x : E)
    (hx : x ∈ Submodule.span ℝ (Set.range b)) :
    ∃ n : ι → ℤ,
      ‖x - integerCombination b n‖ ≤ roundingRadius b ∧
      ∀ ℓ : E →ₗ[ℝ] ℝ,
        |ℓ (x - integerCombination b n)| ≤ observableRoundingRadius b ℓ := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  have hx' : realCombination b a = x := ha
  refine ⟨roundedCoefficients a, ?_, ?_⟩
  · rw [← hx']
    exact norm_rounding_error b a
  · intro ℓ
    rw [← hx']
    exact observable_rounding_error b a ℓ

/-- For an actual basis, every target has a rounded representative. -/
theorem basis_integer_rounding (b : Basis ι ℝ E) (x : E) :
    ∃ n : ι → ℤ,
      ‖x - integerCombination b n‖ ≤ roundingRadius b ∧
      ∀ ℓ : E →ₗ[ℝ] ℝ,
        |ℓ (x - integerCombination b n)| ≤ observableRoundingRadius b ℓ := by
  apply exists_integer_rounding b x
  rw [b.span_eq]
  exact Submodule.mem_top

end FiniteFamily

section Coordinates

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The coordinate-specific error, often much smaller than a common norm bound. -/
def coordinateRoundingRadius (b : ι → κ → ℝ) (j : κ) : ℝ :=
  (∑ i, |b i j|) / 2

omit [Fintype κ] in
theorem coordinateRoundingRadius_nonneg (b : ι → κ → ℝ) (j : κ) :
    0 ≤ coordinateRoundingRadius b j := by
  unfold coordinateRoundingRadius
  positivity

/-- A single integer exponent vector simultaneously approximates all coordinates. -/
theorem exists_coordinate_rounding (b : ι → κ → ℝ) (x : κ → ℝ)
    (hx : x ∈ Submodule.span ℝ (Set.range b)) :
    ∃ n : ι → ℤ, ∀ j,
      |x j - ∑ i, (n i : ℝ) * b i j| ≤ coordinateRoundingRadius b j := by
  obtain ⟨n, _, hn⟩ := exists_integer_rounding b x hx
  refine ⟨n, fun j => ?_⟩
  simpa [integerCombination, observableRoundingRadius, coordinateRoundingRadius]
    using hn (LinearMap.proj j)

/-- Weighted coordinates use the row of the observation matrix, not a generic
operator-norm estimate. The integer vector is common to all weights. -/
theorem exists_weighted_coordinate_rounding (b : ι → κ → ℝ) (x : κ → ℝ)
    (hx : x ∈ Submodule.span ℝ (Set.range b)) :
    ∃ n : ι → ℤ, ∀ w : κ → ℝ,
      |∑ j, w j * (x j - ∑ i, (n i : ℝ) * b i j)| ≤
        (∑ i, |∑ j, w j * b i j|) / 2 := by
  obtain ⟨n, _, hn⟩ := exists_integer_rounding b x hx
  refine ⟨n, fun w => ?_⟩
  let ℓ : (κ → ℝ) →ₗ[ℝ] ℝ := ∑ j, w j • LinearMap.proj j
  simpa [ℓ, integerCombination, observableRoundingRadius]
    using hn ℓ

end Coordinates

section Exponentiation

/-- A logarithmic additive error gives a two-sided multiplicative error. -/
theorem exp_bounds_of_abs_sub_le {u v C : ℝ} (h : |u - v| ≤ C) :
    Real.exp (-C) * Real.exp v ≤ Real.exp u ∧
      Real.exp u ≤ Real.exp C * Real.exp v := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A diagonal positive scaling induced by an exponent vector. This definition
alone does not assert preservation of any arithmetic lattice or polynomial. -/
def logScaledValue (b : ι → κ → ℝ) (q : κ → ℝ) (n : ι → ℤ) (j : κ) : ℝ :=
  q j * Real.exp (∑ i, (n i : ℝ) * b i j)

omit [Fintype κ] in
theorem logScaledValue_pos (b : ι → κ → ℝ) (q : κ → ℝ)
    (hq : ∀ j, 0 < q j) (n : ι → ℤ) (j : κ) :
    0 < logScaledValue b q n j :=
  mul_pos (hq j) (Real.exp_pos _)

/-- The logarithmic displacement must lie in the span of the unit-log vectors.
Under precisely this hypothesis, rounding proves the claimed scaling bounds. -/
theorem exists_log_scaling (b : ι → κ → ℝ) (q w : κ → ℝ) (T : ℝ)
    (hq : ∀ j, 0 < q j) (hT : 0 < T)
    (hspan : (fun j => w j * Real.log T - Real.log (q j)) ∈
      Submodule.span ℝ (Set.range b)) :
    ∃ n : ι → ℤ, ∀ j,
      Real.exp (-coordinateRoundingRadius b j) * T ^ (w j) ≤ logScaledValue b q n j ∧
      logScaledValue b q n j ≤ Real.exp (coordinateRoundingRadius b j) * T ^ (w j) := by
  obtain ⟨n, hn⟩ := exists_coordinate_rounding b _ hspan
  refine ⟨n, fun j => ?_⟩
  have herr : |(Real.log (q j) + ∑ i, (n i : ℝ) * b i j) -
      w j * Real.log T| ≤ coordinateRoundingRadius b j := by
    have hneg : (Real.log (q j) + ∑ i, (n i : ℝ) * b i j) - w j * Real.log T =
        -(w j * Real.log T - Real.log (q j) - ∑ i, (n i : ℝ) * b i j) := by ring
    rw [hneg, abs_neg]
    exact hn j
  have he := exp_bounds_of_abs_sub_le herr
  have htarget : Real.exp (w j * Real.log T) = T ^ (w j) := by
    rw [Real.rpow_def_of_pos hT]
    congr 1
    ring
  have hvalue : Real.exp (Real.log (q j) + ∑ i, (n i : ℝ) * b i j) =
      logScaledValue b q n j := by
    rw [Real.exp_add, Real.exp_log (hq j)]
    rfl
  rwa [htarget, hvalue] at he

end Exponentiation

section CubicScaling

variable {ι : Type*} [Fintype ι]

/-- The axial and complex-modulus exponents for a cubic field of signature `(1,1)`.
The complex modulus occurs with multiplicity two in the norm. -/
def cubicScalingWeight (j : Fin 2) : ℝ := if j = 0 then 1 else -(1 / 2)

theorem cubicScalingWeight_norm_relation :
    cubicScalingWeight 0 + 2 * cubicScalingWeight 1 = 0 := by
  norm_num [cubicScalingWeight]

omit [Fintype ι] in
/-- One nonzero norm-preserving cubic logarithmic direction spans the entire
signature-`(1,1)` logarithmic norm hyperplane. -/
theorem cubic_log_span (v x : Fin 2 → ℝ) (hv0 : v 0 ≠ 0)
    (hv : v 0 + 2 * v 1 = 0) (hx : x 0 + 2 * x 1 = 0) :
    x ∈ Submodule.span ℝ (Set.range (fun _ : Fin 1 => v)) := by
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
  refine ⟨fun _ => x 0 / v 0, ?_⟩
  simp only [Fin.sum_univ_one]
  ext j
  fin_cases j
  · simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  · simp only [Pi.smul_apply, smul_eq_mul]
    apply (div_mul_eq_mul_div _ _ _).trans
    apply (div_eq_iff hv0).mpr
    change x 0 * v 1 = x 1 * v 0
    have hv1 : v 1 = -(v 0) / 2 := by linarith
    have hx1 : x 1 = -(x 0) / 2 := by linarith
    rw [hv1, hx1]
    ring

omit [Fintype ι] in
/-- Product-form normalization implies the logarithmic norm relation. -/
theorem cubic_log_norm_relation (q : Fin 2 → ℝ) (hq : ∀ j, 0 < q j)
    (hnorm : q 0 * (q 1) ^ 2 = 1) :
    Real.log (q 0) + 2 * Real.log (q 1) = 0 := by
  have h := congrArg Real.log hnorm
  rw [Real.log_mul (hq 0).ne' (pow_ne_zero 2 (hq 1).ne'), Real.log_pow, Real.log_one] at h
  norm_num at h
  exact h

omit [Fintype ι] in
/-- In a normalized cubic norm block, the span condition is verified from a
single nonzero unit-log direction and its norm relation. -/
theorem cubic_scaling_displacement_mem_span (v q : Fin 2 → ℝ) (T : ℝ)
    (hv0 : v 0 ≠ 0) (hv : v 0 + 2 * v 1 = 0)
    (hq : ∀ j, 0 < q j) (hnorm : q 0 * (q 1) ^ 2 = 1) :
    (fun j => cubicScalingWeight j * Real.log T - Real.log (q j)) ∈
      Submodule.span ℝ (Set.range (fun _ : Fin 1 => v)) := by
  apply cubic_log_span v _ hv0 hv
  have h := cubic_log_norm_relation q hq hnorm
  norm_num [cubicScalingWeight]
  linarith

/-- Specialization to axial scale `T` and normal scale `1 / sqrt T`.
The explicit span hypothesis prevents assuming that an unavailable unit
direction, or a change of algebraic norm, can be achieved by rounding. -/
theorem exists_cubic_scaling (b : ι → Fin 2 → ℝ) (q : Fin 2 → ℝ) (T : ℝ)
    (hq : ∀ j, 0 < q j) (hT : 0 < T)
    (hspan : (fun j => cubicScalingWeight j * Real.log T - Real.log (q j)) ∈
      Submodule.span ℝ (Set.range b)) :
    ∃ n : ι → ℤ,
      Real.exp (-coordinateRoundingRadius b 0) * T ≤ logScaledValue b q n 0 ∧
      logScaledValue b q n 0 ≤ Real.exp (coordinateRoundingRadius b 0) * T ∧
      Real.exp (-coordinateRoundingRadius b 1) / Real.sqrt T ≤ logScaledValue b q n 1 ∧
      logScaledValue b q n 1 ≤ Real.exp (coordinateRoundingRadius b 1) / Real.sqrt T := by
  obtain ⟨n, hn⟩ := exists_log_scaling b q cubicScalingWeight T hq hT hspan
  have hp : T ^ (-(1 / 2) : ℝ) = (Real.sqrt T)⁻¹ := by
    rw [Real.rpow_neg hT.le, ← Real.sqrt_eq_rpow]
  have ha : Real.exp (-coordinateRoundingRadius b 0) * T ≤ logScaledValue b q n 0 ∧
      logScaledValue b q n 0 ≤ Real.exp (coordinateRoundingRadius b 0) * T := by
    simpa [cubicScalingWeight] using hn 0
  have hb : Real.exp (-coordinateRoundingRadius b 1) / Real.sqrt T ≤ logScaledValue b q n 1 ∧
      logScaledValue b q n 1 ≤ Real.exp (coordinateRoundingRadius b 1) / Real.sqrt T := by
    have hb' := hn (1 : Fin 2)
    have hw : cubicScalingWeight (1 : Fin 2) = -(1 / 2 : ℝ) := by
      norm_num [cubicScalingWeight]
    rw [hw, hp] at hb'
    simpa only [div_eq_mul_inv] using hb'
  exact ⟨n, ha.1, ha.2, hb.1, hb.2⟩

omit [Fintype ι] in
/-- A concrete normalized cubic norm block needs only one nonzero unit-log
generator. The analytic constants are explicit, and the exponent is an integer. -/
theorem single_cubic_unit_rounding (v q : Fin 2 → ℝ) (T : ℝ)
    (hv0 : v 0 ≠ 0) (hv : v 0 + 2 * v 1 = 0)
    (hq : ∀ j, 0 < q j) (hnorm : q 0 * (q 1) ^ 2 = 1) (hT : 0 < T) :
    ∃ k : ℤ,
      Real.exp (-(|v 0| / 2)) * T ≤ q 0 * Real.exp ((k : ℝ) * v 0) ∧
      q 0 * Real.exp ((k : ℝ) * v 0) ≤ Real.exp (|v 0| / 2) * T ∧
      Real.exp (-(|v 1| / 2)) / Real.sqrt T ≤ q 1 * Real.exp ((k : ℝ) * v 1) ∧
      q 1 * Real.exp ((k : ℝ) * v 1) ≤ Real.exp (|v 1| / 2) / Real.sqrt T := by
  obtain ⟨n, hn⟩ := exists_cubic_scaling (fun _ : Fin 1 => v) q T hq hT
    (cubic_scaling_displacement_mem_span v q T hv0 hv hq hnorm)
  refine ⟨n 0, ?_⟩
  simpa [coordinateRoundingRadius, logScaledValue] using hn

end CubicScaling

end CubicLattice
