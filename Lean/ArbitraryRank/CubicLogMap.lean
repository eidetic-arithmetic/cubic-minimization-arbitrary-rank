import CubicUnitGroup

/-! A maximum principle for the logarithm matrix of a family of
candidate generators. The row index refers to a real slot and the
column index to a generator. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {β : Type} [Fintype β]

def logMap (M : β → β → ℝ) : (β → ℝ) →ₗ[ℝ] (β → ℝ) where
  toFun x k := ∑ i, M k i * x i
  map_add' x y := by funext k; simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext k
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem logMap_apply (M : β → β → ℝ) (x) (k) : logMap M x k = ∑ i, M k i * x i := rfl

theorem logMap_onto {M : β → β → ℝ}
    (h : ∀ (x : β → ℝ) k, 0 < x k → (∀ i, |x i| ≤ x k) → 0 < logMap M x k) :
    Function.Surjective (logMap M) := by
  apply LinearMap.injective_iff_surjective.mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  funext i
  by_contra hne
  have hp : 0 < |x i| := abs_pos.mpr hne
  obtain ⟨k,_,hk⟩ := Finset.univ.exists_max_image (fun j => |x j|) ⟨i,Finset.mem_univ _⟩
  have hpos := lt_of_lt_of_le hp (hk i (Finset.mem_univ _))
  rcases le_total 0 (x k) with h0|h0
  · rw [abs_of_nonneg h0] at hpos
    have hd := h x k hpos fun j => (hk j (Finset.mem_univ _)).trans_eq (abs_of_nonneg h0)
    rw [hx,Pi.zero_apply] at hd
    exact (lt_irrefl _) hd
  · rw [abs_of_nonpos h0] at hpos
    have hd := h (-x) k hpos fun j => by
      rw [Pi.neg_apply,Pi.neg_apply,abs_neg]
      exact (hk j (Finset.mem_univ _)).trans_eq (abs_of_nonpos h0)
    rw [map_neg,hx,neg_zero,Pi.zero_apply] at hd
    exact (lt_irrefl _) hd

#print axioms logMap_onto
end CubicMin
