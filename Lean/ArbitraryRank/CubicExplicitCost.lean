import CubicExplicitMerge

/-! Cost of merging two terms at finite and infinite places. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Fintype (card)
variable {K : Type} [Field K] [NumberField K] {ι : Type}


variable {x : ι → K} {b r : ℕ} {T : Finset (FinitePlace K)}

def fee (b r : ℕ) := r + 2*b

theorem factor_cost (h : Data K b) {u : K} (hu : logHeight₁ u ≤ r) :
    logHeight₁ (u + 1) ≤ fee b r := by
  apply (logHeight₁_add_le ..).trans
  rw [totalWeight_eq_finrank,logHeight₁_one,add_zero,fee]
  push_cast
  rw [add_comm,mul_comm]
  exact add_le_add hu (mul_le_mul (Real.log_le_self (by norm_num)) h.cast
    (by positivity) (by norm_num))

theorem merge_places (h : Data K b) (ht : price T ≤ b)
    (hl : Live x) (hu : ∀ i, UnitAt T (x i))
    (i : ι) (j : {t // t ≠ i}) (hr : logHeight₁ (x i / x j.val) ≤ r) :
    ∃ U, price U ≤ ((b + 2 * fee b r : ℕ) : ℝ) ∧ ∀ k, UnitAt U (merge x i j k) := by
  obtain ⟨S,hs,hp⟩ := unit_price (factor_ne hl i j)
  refine ⟨T ∪ S,(price_union ..).trans ?_,?_⟩
  · push_cast
    exact add_le_add ht (hp.trans (mul_le_mul_of_nonneg_left (factor_cost h hr) (by norm_num)))
  intro k
  by_cases e : k = j
  · subst k
    rw [factor_sum hl]
    exact (hs.enlarge Finset.subset_union_right).mul ((hu _).enlarge Finset.subset_union_left)
  rw [merge,ite_eq_right e,zero_add]
  exact (hu _).enlarge Finset.subset_union_left

theorem merge_cost (h : Data K b) {H : ℝ}
    (hl : Live x) (hh : ∀ i, logHeight₁ (x i) ≤ H)
    (i : ι) (j : {t // t ≠ i}) (hr : logHeight₁ (x i / x j.val) ≤ r)
    (k : {t // t ≠ i}) : logHeight₁ (merge x i j k) ≤ H + fee b r := by
  by_cases e : k = j
  · subst k
    rw [factor_sum hl,add_comm H]
    exact (logHeight₁_mul_le (x i / x j.val + 1) (x j.val)).trans (add_le_add (factor_cost h hr) (hh _))
  rw [merge,ite_eq_right e,zero_add]
  exact le_add_of_le_of_nonneg (hh _) (Nat.cast_nonneg _)

theorem merge_at (h : Data K b) (hl : Live x)
    (i : ι) (j : {t // t ≠ i}) (hr : logHeight₁ (x i / x j.val) ≤ r)
    (w : InfinitePlace K) (k : {t // t ≠ i}) :
    Real.log (w (x k.val)) ≤ Real.log (w (merge x i j k)) + fee b r := by
  by_cases e : k = j
  · subst k
    rw [factor_sum hl,map_mul,Real.log_mul (show w (x i / x j.val + 1) ≠ 0 from (InfinitePlace.pos_iff.mpr (factor_ne hl i j)).ne')
      (show w (x j.val) ≠ 0 from (InfinitePlace.pos_iff.mpr (hl.nz _)).ne')]
    have ht := (neg_le_neg (factor_cost h hr)).trans (at_inverse w)
    linarith
  rw [merge,ite_eq_right e,zero_add]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

#print axioms merge_places
#print axioms merge_at
end CubicMin.Explicit
