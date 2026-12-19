import CubicExplicitMerge

/-! The easy estimate outside the exceptional sets of the numerical theorem. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Fintype (card)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]


theorem tuple_cost {x : ι → K} {s : ℕ} {H : ℝ} (hc : card ι ≤ s)
    (hH : 0 ≤ H) (hh : ∀ i, logHeight₁ (x i) ≤ H) : logHeight x ≤ s*H := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  exact (tuple_bound x).trans (hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hH))

theorem easy {x : ι → K} {s n : ℕ} {H : ℝ} (hc : card ι ≤ s)
    (hH : 0 ≤ H) (hh : ∀ i, logHeight₁ (x i) ≤ H) (hl : Live x)
    (w : InfinitePlace K) (j : ι)
    (he : Real.exp (-(1/((n:ℝ)+1)) * logHeight x) < w (∑ i, x i) / w (x j)) :
    Real.log (w (x j)) ≤ Real.log (w (∑ i, x i)) + s * H / (n+1) := by
  have : Nonempty ι := ⟨j⟩
  have h := Real.log_le_log (Real.exp_pos _) he.le
  rw [Real.log_exp,Real.log_div (show w (∑ i, x i) ≠ 0 from (InfinitePlace.pos_iff.mpr hl.total).ne') (show w (x j) ≠ 0 from (InfinitePlace.pos_iff.mpr (hl.nz _)).ne'),
    neg_mul,one_div,inv_mul_eq_div] at h
  have h' := div_le_div_of_nonneg_right (tuple_cost hc hH hh)
    (by positivity : 0 ≤ (n:ℝ)+1)
  linarith

theorem near_pair (A : EffectiveSubspace.Statement) {b n s : ℕ} (h : Data K b)
    (hc : card ι + 1 ≤ b) (h₂ : 2 ≤ card ι) (hb : n ≤ b) (hs : card ι ≤ s)
    {T : Finset (FinitePlace K)} (ht : price T ≤ b)
    {x : ι → K} (hl : Live x) (hu : ∀ i, UnitAt T (x i))
    (w : InfinitePlace K) (j : ι)
    (he : w (∑ i, x i) / w (x j) ≤ Real.exp (-(1/((n:ℝ)+1)) * logHeight x)) :
    pair x (ratios (s+1) b) := by
  rcases near_cut A h hc h₂ hb ht x hl.nz hu w j he with hr|⟨y,hy,he',hh⟩
  · exact (pair_of_small h₂ hr).mono (by rw [ratios];omega)
  exact relation_pair (zero_law A K s) h hs (by omega) ht hl.nz hu y hy he' hh

#print axioms easy
#print axioms near_pair
end CubicMin.Explicit
