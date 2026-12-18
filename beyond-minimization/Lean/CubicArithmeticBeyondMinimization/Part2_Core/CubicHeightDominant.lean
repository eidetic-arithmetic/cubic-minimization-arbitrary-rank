import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightGrid

/-! A real root of a nonzero integral polynomial is bounded by the sum of its coefficient magnitudes. -/

set_option autoImplicit false
namespace CubicMin.Height



theorem dominates {L : ℕ} (a : Fin L → ℤ) (ha : ∃ i, a i ≠ 0)
    {y : ℝ} (hy : 1 ≤ y) (hb : (∑ i, |(a i:ℝ)|) < y) :
    (∑ i, (a i:ℝ)*y^i.val) ≠ 0 := by
  classical
  let T := Finset.univ.filter (fun i => a i ≠ 0)
  have hn : T.Nonempty := by
    obtain ⟨i,hi⟩ := ha
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let k := T.max' hn
  have hk : a k ≠ 0 := (Finset.mem_filter.mp (T.max'_mem hn)).2
  have hy' : 0 < y := by linarith
  have hlow : 1 ≤ |(a k:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |a k| by have := abs_pos.mpr hk; omega)
  let U := Finset.univ.erase k
  have hbound : |∑ i ∈ U, (a i:ℝ)*y^i.val| * y < y^k.val*y := by
    calc
      _ ≤ (∑ i ∈ U, |(a i:ℝ)*y^i.val|)*y :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hy'.le
      _ ≤ ∑ i ∈ U, y^k.val*|(a i:ℝ)| := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hai : a i = 0
        · simp [hai]
        have hle : i ≤ k := T.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hai⟩)
        have hlt : i.val + 1 ≤ k.val := lt_of_le_of_ne hle (Finset.mem_erase.mp hi).1
        rw [abs_mul,abs_of_nonneg (pow_nonneg hy'.le _),mul_assoc,mul_comm (y^k.val),
          ← pow_succ]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy hlt) (abs_nonneg _)
      _ = y^k.val * ∑ i ∈ U, |(a i:ℝ)| := (Finset.mul_sum _ _ _).symm
      _ < y^k.val*y := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        apply lt_of_le_of_lt _ hb
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun i _ _ => abs_nonneg _)
  intro hz
  have he : (∑ i ∈ U, (a i:ℝ)*y^i.val) = -((a k:ℝ)*y^k.val) := by
    apply eq_neg_of_add_eq_zero_left
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ k)).trans hz
  rw [he,abs_neg,abs_mul,abs_of_nonneg (pow_nonneg hy'.le _)] at hbound
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (pow_nonneg hy'.le _) hlow) hy'.le)) hbound

end CubicMin.Height
