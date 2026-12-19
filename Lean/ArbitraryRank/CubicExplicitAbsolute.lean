import CubicExplicitShort
import CubicExplicitProduct
import CubicExplicitScalar

/-! For an integer vector the finite places contribute at most one. A single bound on its ordinary coordinates controls its relative projective height. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Fintype (card)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]


def intVec (K : Type) [Field K] (z : ι → ℤ) : ι → K := fun i => (z i:K)

omit [Fintype ι] in
theorem int_ne {z : ι → ℤ} (h : z ≠ 0) : intVec K z ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact fun e => hi (Int.cast_eq_zero.mp (show (z i : K) = 0 from congrFun e i))

theorem finite_small (z : ι → ℤ) (hx : intVec K z ≠ 0) :
    mulHeight (intVec K z) ≤ localSize ∅ (intVec K z) := by
  rw [NumberField.mulHeight_eq hx,localSize,Finset.prod_empty]
  apply mul_le_mul_of_nonneg_left
  · have : Nonempty ι := ⟨(Function.ne_iff.mp hx).choose⟩
    rw [finprod_def]
    split
    · apply Finset.prod_le_one₀
      · exact fun w _ => (norm_pos w.val hx).le
      exact fun w _ => ciSup_le fun i => finite_integral (isIntegral_intCast (z i)) w
    · exact le_rfl
  exact Finset.prod_nonneg fun w _ => pow_nonneg (norm_pos _ hx).le _

theorem local_bound {z : ι → ℤ} (hx : intVec K z ≠ 0) {B : ℝ} (hz : ∀ i, |(z i:ℝ)| ≤ B) :
    localSize ∅ (intVec K z) ≤ B^(finrank ℚ K) := by
  have : Nonempty ι := ⟨(Function.ne_iff.mp hx).choose⟩
  rw [localSize,Finset.prod_empty,mul_one,← InfinitePlace.sum_mult_eq,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (norm_pos _ hx).le _)
    (fun v _ => pow_le_pow_left₀ (norm_pos _ hx).le ?_ _)
  apply ciSup_le
  intro i
  change v ((z i):K) ≤ B
  rw [← v.norm_embedding_eq,map_intCast,Complex.norm_intCast]
  exact hz i

theorem height_product {B t : ℝ} {x : ι → K} {n : ℕ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hh : mulHeight x ≤ B^(finrank ℚ K)) (he : t^(n+1) * B ≤ 1) :
    t^(finrank ℚ K) ≤ Real.exp (-(1/((n:ℝ)+1)) * logHeight x) := by
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) (Real.exp_pos _).le
  rw [← Real.exp_nat_mul,Nat.cast_succ,
    show ((n:ℝ)+1) * (-(1/((n:ℝ)+1)) * logHeight x) = -logHeight x by field_simp,
    Real.exp_neg,logHeight_eq_log_mulHeight,Real.exp_log (mulHeight_pos _),
    ← one_div,le_div_iff₀ (mulHeight_pos _)]
  rw [pow_right_comm]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (by
    rw [← mul_pow];exact pow_le_one₀ (by positivity) he)

#print axioms finite_small
#print axioms local_bound
#print axioms height_product
end CubicMin.Explicit
