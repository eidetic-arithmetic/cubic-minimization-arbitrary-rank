import CubicExplicitDiscriminant
import CubicRelRoot

/-! Convert a common monic equation and denominator into a uniform bound on relative logarithmic heights. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine.Relation Polynomial
open Fintype (card)
variable {K : Type} [Field K] [NumberField K]


theorem finite_integral {z : K} (hz : IsIntegral ℤ z) (v : FinitePlace K) : v z ≤ 1 := by
  let x : 𝓞 K := ⟨z,hz⟩
  rw [← v.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal x

theorem integral_height {z : K} {B : ℕ} (hz : IsIntegral ℤ z)
    (hb : ∀ w : InfinitePlace K, w z ≤ B) : logHeight₁ z ≤ (finrank ℚ K:ℝ)*B := by
  have h (v : FinitePlace K) : (v z).posLog = 0 := by
    rw [Real.posLog_eq_zero_iff,abs_of_nonneg (show 0 ≤ v z from v.val.nonneg _)]
    exact finite_integral hz v
  rw [NumberField.logHeight₁_eq]
  simp only [h,finsum_zero,add_zero]
  rw [← InfinitePlace.sum_mult_eq,Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact max_le (Nat.cast_nonneg _) ((Real.log_le_self (w.val.nonneg _)).trans (hb w))

theorem cauchy_complex {d : ℕ} {f : ℕ → ℤ} {z : ℂ} (h : aeval z (relationPoly d f) = 0) :
    ‖z‖ ≤ ((1 + mass d f:ℕ) : ℝ) := by
  rw [Nat.cast_add,Nat.cast_one]
  by_cases he : ‖z‖ ≤ 1
  · exact he.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have ht := le_of_not_ge he
  have hp : 0 < ‖z‖ ^ d := pow_pos (lt_of_lt_of_le zero_lt_one ht) _
  simp only [relationPoly,map_sub,map_pow,aeval_X,map_sum,map_mul,aeval_C,
    algebraMap_int_eq,Int.coe_castRingHom,sub_eq_zero] at h
  suffices ‖z‖ ≤ (mass d f : ℝ) from this.trans (le_add_of_nonneg_left zero_le_one)
  apply le_of_mul_le_mul_right _ hp
  rw [← pow_succ',← norm_pow,h,mass,Nat.cast_sum,Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul,norm_pow,Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (abs_nonneg _)

omit [NumberField K] in
theorem cauchy_image {d : ℕ} {f : ℕ → ℤ} {z : K} (h : aeval z (relationPoly d f) = 0)
    (σ : K →+* ℂ) : ‖σ z‖ ≤ ((1 + mass d f:ℕ) : ℝ) := by
  apply cauchy_complex
  let φ : K →ₐ[ℤ] ℂ := { σ with commutes' := fun n => map_intCast σ n }
  change aeval (φ z) _ = _
  rw [aeval_algHom_apply,h,map_zero]

def scalarBound (m D d : ℕ) (f : ℕ → ℤ) := m * (1 + mass d f + D)

theorem scalar_height {D d m : ℕ} {f : ℕ → ℤ} {z : K} (hm : finrank ℚ K ≤ m)
    (hD : 0 < D) (h : aeval (D * z) (relationPoly d f) = 0) :
    logHeight₁ z ≤ scalarBound m D d f := by
  have hi : IsIntegral ℤ ((D:K)*z) := ⟨_,Machine.Relation.monic _ _,h⟩
  have hs := integral_height hi (fun w => (w.norm_embedding_eq _).symm.le.trans
    (cauchy_image h w.embedding))
  have ht := integral_height (z := (D:K)) (B := D) (isIntegral_natCast _) (fun w => by
    rw [← w.norm_embedding_eq,map_natCast,Complex.norm_natCast])
  have hd : (D:K) ≠ 0 := by exact_mod_cast hD.ne'
  have he := logHeight₁_mul_le ((D:K)⁻¹) (D*z)
  rw [inv_mul_cancel_left₀ hd,logHeight₁_inv] at he
  apply he.trans
  apply (add_le_add ht hs).trans
  rw [add_comm,← mul_add,scalarBound,Nat.cast_mul,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (Nat.cast_nonneg _)

#print axioms finite_integral
#print axioms scalar_height
end CubicMin.Explicit
