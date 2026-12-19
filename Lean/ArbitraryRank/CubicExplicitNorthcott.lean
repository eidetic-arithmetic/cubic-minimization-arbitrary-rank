import CubicExplicitScalar

/-! Explicit denominator, degree and coefficient bounds for real embeddings of a scalar of bounded height. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine.Relation Polynomial
open Fintype (card)
variable {K : Type} [Field K] [NumberField K]


theorem short_den {z : K} {b : ℕ} (h : logHeight₁ z ≤ b) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 3^b ∧ IsIntegral ℤ ((D:K)*z) := by
  obtain ⟨D,hd,hh,hi⟩ := exists_nat_le_mulHeight₁ z
  refine ⟨D,Nat.pos_of_ne_zero hd,?_,hi⟩
  rw [logHeight₁_eq_log_mulHeight₁] at h
  have hb : Real.log (D:ℝ) ≤ b :=
    (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)) hh).trans h
  have hs : (D:ℝ) ≤ (3:ℝ)^b := by
    apply (Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)) (by positivity)).mp
    rw [Real.log_pow]
    exact hb.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      ((Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le))
  exact_mod_cast hs

theorem den_arch {z : K} {b D : ℕ} (h : logHeight₁ z ≤ b) (hd : D ≤ 3^b)
    (φ : K →+* ℂ) : ‖φ (D*z)‖ ≤ (((3^b)*(3^b):ℕ) : ℝ) := by
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,Nat.cast_mul]
  refine mul_le_mul (Nat.cast_le.mpr hd) ?_ (norm_nonneg _) (Nat.cast_nonneg _)
  push_cast
  exact (InfinitePlace.le_iff_le z _).mp (place_le h) φ

def coeffLimit (m b : ℕ) := ((3^b)*(3^b))^m * 2^m

theorem coeff_le {m b D : ℕ} {z : K} (hm : finrank ℚ K ≤ m) (h : logHeight₁ z ≤ b)
    (hd : D ≤ 3^b) (hi : IsIntegral ℤ ((D:K)*z)) (i : ℕ) :
    |(minpoly ℤ ((D:K)*z)).coeff i| ≤ (coeffLimit m b : ℤ) := by
  have he := Embeddings.coeff_bdd_of_norm_le (den_arch h hd) i
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,coeff_map,
    algebraMap_int_eq,Int.coe_castRingHom,Int.norm_cast_rat,Int.norm_eq_abs] at he
  have hl : 1 ≤ (((3^b)*(3^b):ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (by positivity))
  rw [max_eq_left hl] at he
  have hs : (finrank ℚ K).choose (finrank ℚ K / 2) ≤ 2^m :=
    (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by decide) hm)
  have hu := he.trans (mul_le_mul (pow_le_pow_right₀ hl hm) (Nat.cast_le.mpr hs)
    (Nat.cast_nonneg _) (by positivity))
  unfold coeffLimit
  exact_mod_cast hu

theorem short_poly {m b : ℕ} {z : K} (hm : finrank ℚ K ≤ m) (h : logHeight₁ z ≤ b) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 3^b ∧ ∃ d ≤ m, ∃ f : ℕ → ℤ,
      (∀ i, |f i| ≤ (coeffLimit m b : ℤ)) ∧ aeval (D*z) (relationPoly d f) = 0 := by
  obtain ⟨D,hD,hd,hi⟩ := short_den h
  let p := minpoly ℤ ((D:K)*z)
  have hp := minpoly.monic hi
  have hc := minpoly.natDegree_le (A := ℚ) ((D:K)*z)
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
    hp.natDegree_map _] at hc
  let f := fun i => -(X*p).coeff i
  refine ⟨D,hD,hd,p.natDegree,hc.trans hm,f,?_,?_⟩
  · intro i
    unfold f
    rw [abs_neg]
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_X_mul]
      exact coeff_le hm h hd hi i
  have hs : relationPoly p.natDegree f = X*p := by
    have he := (monic_X.mul hp).as_sum
    rw [natDegree_X_mul hp.ne_zero] at he
    refine Eq.trans ?_ he.symm
    simp [relationPoly,f,p,Finset.sum_neg_distrib]
  rw [hs,map_mul]
  simp [p,minpoly.aeval]

#print axioms short_poly
end CubicMin.Explicit
