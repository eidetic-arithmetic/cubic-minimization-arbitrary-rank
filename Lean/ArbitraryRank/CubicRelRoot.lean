import CubicRelEquation

/-! The monic equation controls the conjugate sizes and the degree of every entry. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois
open Polynomial


def mass (d : ℕ) (f : ℕ → ℤ) := ∑ i ∈ Finset.range (d+1), (f i).natAbs

variable {d D : ℕ} {f : ℕ → ℤ} {z : K}

theorem root_g (h : aeval z (relationPoly d f) = 0) (g : G) :
    aeval (g z) (relationPoly d f) = 0 := by
  change aeval (g.restrictScalars ℤ z) _ = _
  rw [aeval_algHom_apply,h,map_zero]

theorem cauchy (hD : 0 < D) (h : aeval z (relationPoly d f) = 0) :
    ‖embed z‖ ≤ (↑(D + mass d f) : ℝ) := by
  rw [Nat.cast_add]
  by_cases he : ‖embed z‖ ≤ 1
  · exact he.trans ((show (1:ℝ) ≤ D by exact_mod_cast hD).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have ht := le_of_not_ge he
  have hp : 0 < ‖embed z‖ ^ d := pow_pos (lt_of_lt_of_le zero_lt_one ht) _
  simp only [relationPoly,map_sub,map_pow,aeval_X,map_sum,map_mul,aeval_C,
    algebraMap_int_eq,Int.coe_castRingHom,sub_eq_zero] at h
  have heq := congrArg embed h
  simp only [map_pow,map_sum,map_mul,map_intCast] at heq
  suffices ‖embed z‖ ≤ (mass d f : ℝ) from this.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_right _ hp
  rw [← pow_succ',← norm_pow,heq,mass,Nat.cast_sum,Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul,norm_pow,Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (abs_nonneg _)

theorem integral (h : aeval z (relationPoly d f) = 0) : IsIntegral ℤ z :=
  ⟨_,monic d f,h⟩

#print axioms root_g
#print axioms cauchy
#print axioms integral
end CubicMin.Machine.Relation
