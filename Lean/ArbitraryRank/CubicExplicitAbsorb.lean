import CubicExplicitBudget

/-! Choose the requested slope before applying the numerical theorem. The fixed additive losses are absorbed outside an explicit box. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Relation Machine.Powers UnitEstimate Hyperreal
open Fintype (card)
variable {m H : ℕ} {M : Op (Fin m)} {R : PowerRow (Fin m)}
  {E : IntermediateField ℚ Galois.K} [NumberField E]


theorem slope_half (H s b : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    s * ((H:ℝ)*v) / ((slope H s b:ℝ)+1) ≤ v / ((b:ℝ)+1) / 2 := by
  unfold slope
  push_cast
  have hp : 0 < (b:ℝ)+1 := by positivity
  field_simp
  nlinarith only [hv]

theorem pay_half {v : ℝ} {H s m b : ℕ} (hv : (exitBox H s m b:ℝ) ≤ v) :
    (loss s (budget H s m b):ℝ) + reserve H s + H ≤ v / ((b:ℝ)+1) / 2 := by
  unfold exitBox at hv
  push_cast at hv
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((le_div_iff₀ (by positivity : (0:ℝ) < b+1)).mpr hv)

theorem absorb {v W Y L a : ℝ} {H s m b : ℕ}
    (hp : 0 ≤ v) (hv : (exitBox H s m b:ℝ) ≤ v) (hw : 0 < W)
    (hy : 0 < Y) (hl : 0 < L) (hb : L ≤ reserve H s) (ha : 0 < a) (hc : -(H:ℝ) ≤ Real.log a)
    (he : Real.log W ≤ Real.log Y + s * ((H:ℝ)*v) / ((slope H s b:ℝ)+1) +
      loss s (budget H s m b)) :
    L*W ≤ a*Y*Real.exp (((b:ℝ)+1)⁻¹ * v) := by
  rw [Real.log_le_log_iff (mul_pos hl hw) (mul_pos (mul_pos ha hy) (Real.exp_pos _)) |>.symm,
    Real.log_mul hl.ne' hw.ne',Real.log_mul (mul_pos ha hy).ne' (Real.exp_pos _).ne',
    Real.log_mul ha.ne' hy.ne',Real.log_exp,inv_mul_eq_div]
  linarith only [he, (Real.log_le_self hl.le).trans hb,hc,slope_half H s b hp,pay_half hv]

namespace Matched
variable (t : Matched E M R H)

theorem reserve_ok (w : InfinitePlace E) :
    1 + ∑ j, w (t.x j none) ≤ reserve H (card R.I) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => place_le (t.cost i none) w
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  unfold reserve
  push_cast
  exact add_le_add le_rfl hh

theorem lower_real (A : EffectiveSubspace.Statement) (h : Data E H) (b : ℕ)
    {z : Fin m → ℤ} (hl : Live (t.term z)) (s : Finset R.I) {i} (hi : i ∈ s)
    (w : InfinitePlace E) (hv : (exitBox H (card R.I) m b:ℝ) ≤ size z) :
    (1 + ∑ j, w (t.x j none))*w (t.term z i) ≤
      w (t.x i none)*w (∑ j ∈ s, t.term z j)*Real.exp (((b:ℝ)+1)⁻¹ * size z) := by
  exact absorb (pos_size z).le hv (InfinitePlace.pos_iff.mpr (t.term_nz _ _))
    (InfinitePlace.pos_iff.mpr (hl s ⟨i,hi⟩))
    (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => w.val.nonneg _))
    (t.reserve_ok w) (InfinitePlace.pos_iff.mpr (t.nz _ _))
    ((neg_le_neg (t.cost i none)).trans (at_inverse w)) (t.near_sum A h b hl s hi w)

end Matched

#print axioms Matched.lower_real
end CubicMin.Explicit
