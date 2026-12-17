import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

namespace CubicCertificateBounds
open MeasureTheory
open scoped ENNReal

abbrev Triple := Fin 3 → ℝ

noncomputable def radii (B t : ℝ) : Triple := ![B*t^2,B/t,B/t]

theorem box_volume {B t : ℝ} (hB : 0 ≤ B) (ht : 0 < t) :
    volume (Set.Icc (-radii B t) (radii B t)) = ENNReal.ofReal (8*B^3) := by
  rw [Real.volume_Icc_pi, Fin.prod_univ_three]
  simp only [Pi.neg_apply,sub_neg_eq_add,radii,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,Matrix.cons_val_two]
  simp only [← ENNReal.ofReal_mul (by positivity : 0 ≤ B*t^2+B*t^2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (B*t^2+B*t^2)*(B/t+B/t))]
  congr 1
  field_simp
  ring

/-- Anisotropic boxes of constant volume contain a nonzero order-lattice point
at every positive scale. Real and imaginary parts are measured separately. -/
theorem minkowski_at_every_scale (L : AddSubgroup Triple) [Countable L]
    {F : Set Triple} (fund : IsAddFundamentalDomain L F volume) {B : ℝ} (hB : 0 ≤ B)
    (large : volume F * 8 < ENNReal.ofReal (8*B^3)) (t : ℝ) (ht : 0 < t) :
    ∃ x : L, x ≠ 0 ∧ ∀ j, |(x : Triple) j| ≤ radii B t j := by
  let r := radii B t
  have hv : volume F * 2 ^ Module.finrank ℝ Triple < volume (Set.Icc (-r) r) := by
    rw [show Module.finrank ℝ Triple = 3 by simp [Triple, Module.finrank_pi],
      show (2 : ℝ≥0∞)^3 = 8 by norm_num, show volume (Set.Icc (-r) r) = _ from box_volume hB ht]
    exact large
  have hs (x : Triple) (hx : x ∈ Set.Icc (-r) r) : -x ∈ Set.Icc (-r) r := by
    exact ⟨fun i => neg_le_neg (hx.2 i), fun i => by simpa using neg_le_neg (hx.1 i)⟩
  obtain ⟨x,hx,hmem⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    fund hs (convex_Icc _ _) hv
  exact ⟨x,hx,fun j => abs_le.mpr ⟨hmem.1 j,hmem.2 j⟩⟩

/-- The norm is a nonzero integer. This gives the complementary lower bounds
in the real and complex embeddings in squared absolute-value coordinates. -/
theorem balanced_from_norm {B v s w : ℝ} (hB : 0 < B) (hv : 0 < v) (hs : 0 ≤ s)
    (hw : 0 ≤ w) (hn : 1 ≤ s*w) (smax : s ≤ B*v) (wmax : w ≤ B^2/v) :
    v/B^2 ≤ s ∧ 1/(B*v) ≤ w ∧ s*w ≤ B^3 := by
  have hsm := mul_le_mul_of_nonneg_left wmax hs
  have hwm := mul_le_mul_of_nonneg_right smax hw
  have top := mul_le_mul smax wmax hw (by positivity : 0 ≤ B*v)
  constructor
  · rw [div_le_iff₀ (sq_pos_of_pos hB)]
    rw [← mul_div_assoc, le_div_iff₀ hv] at hsm
    nlinarith only [mul_le_mul_of_nonneg_right hn hv.le,hsm]
  constructor
  · rw [div_le_iff₀ (mul_pos hB hv)]
    nlinarith only [hn,hwm]
  · calc
      _ ≤ (B*v)*(B^2/v) := top
      _ = B^3 := by field_simp; ring

/-- Size growth when expanding a path of integral quadratic maps. -/
theorem expansion_bound (bits : ℕ → ℕ) (D : ℕ) (step : ∀ i, bits (i+1) ≤ 2*bits i+D) (s : ℕ) :
    bits s+D ≤ 2^s*(bits 0+D) := by
  induction s with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ 2*(bits k+D) := by have h := step k; omega
      _ ≤ 2*(2^k*(bits 0+D)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

/-- Removing the three off-diagonal terms at the conjugate nodes is exactly
a shear of the split norm. The residual terms have degree at least two in y. -/
theorem three_node_shear (x₁ x₂ x₃ b₁ b₂ b₃ y : ℚ) :
    (x₁+y*b₁)*(x₂+y*b₂)*(x₃+y*b₃) =
    x₁*x₂*x₃+y*(b₁*x₂*x₃+b₂*x₁*x₃+b₃*x₁*x₂)+
    y^2*(b₁*b₂*x₃+b₁*b₃*x₂+b₂*b₃*x₁)+y^3*b₁*b₂*b₃ := by ring

end CubicCertificateBounds
