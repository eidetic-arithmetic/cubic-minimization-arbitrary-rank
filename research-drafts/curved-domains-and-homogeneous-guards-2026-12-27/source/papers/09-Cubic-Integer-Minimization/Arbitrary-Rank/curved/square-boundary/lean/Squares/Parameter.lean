import Squares.Uniform

/-!
One polynomial parameter, arbitrary finite dimension and arbitrary degree.
There is an eventual dichotomy. A fixed polynomial direction gives
unboundedness in every large fibre, or exact minimizers and minimum
values are rational polynomials on progressions.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter

variable {I : Type} [Fintype I] {H : Matrix I I ℤ[X]} {b : I → ℤ[X]} {d : ℤ}

def Descends (H : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d : ℤ) :=
  ∃ v : I → ℤ[X], ∀ᶠ x in atTop, ∀ m : ℤ, ∀ᶠ t : ℤ in atTop,
    cost H b d x (fun i => t * eval x (v i)) < m

theorem pair_square (H : Matrix I I ℤ[X]) (v : I → ℤ[X]) (p : ℤ[X]) :
    pair H (p • v) (p • v) = p^2 * pair H v v := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

theorem line_cost (H : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d x t : ℤ) (v : I → ℤ[X]) :
    cost H b d x (fun i => t * eval x (v i)) =
      d * eval x (pair H v v) * t^2 + 2 * eval x (plin b v) * t := by
  have e : evalVec x (C t • v) = fun i => t * eval x (v i) := by
    funext i
    simp [evalVec]
  rw [← e,← eval_pen,pen,pair_square,plin_scale]
  simp only [eval_mul,eval_add,eval_C,eval_pow,eval_ofNat]
  ring

theorem line_small (q a m : ℤ) (h : q < 0 ∨ (q = 0 ∧ a < 0)) :
    ∀ᶠ t in atTop, q*t^2 + a*t < m := by
  filter_upwards [eventually_ge_atTop (1 : ℤ),eventually_ge_atTop (a+|m|+1),
    eventually_ge_atTop (|m|+1)] with t ht hn hm
  have h0 := neg_le_abs m
  have hab := abs_nonneg m
  rcases h with hq | ⟨hq,ha⟩
  · have u := mul_le_mul_of_nonneg_right (show q ≤ -1 by omega) (sq_nonneg t)
    have w := mul_le_mul_of_nonneg_right hn (show 0 ≤ t by omega)
    have z := mul_le_mul_of_nonneg_left ht hab
    linarith only [ht,h0,u,w,z]
  · rw [hq,zero_mul,zero_add]
    have u := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) (show 0 ≤ t by omega)
    linarith only [u,h0,hm]

theorem descent_negative (hs : ∀ i j, H i j = H j i)
    (h : ¬PositiveTail H) (hd : 0 < d) : Descends H b d := by
  obtain ⟨v,hv⟩ := negative_vector hs h
  refine ⟨v,hv.mono fun x hx m => ?_⟩
  simpa only [line_cost] using
    line_small _ (2*eval x (plin b v)) m (Or.inl (mul_neg_of_pos_of_neg hd hx))

theorem descent_drift (h : ¬NoDrift H b) : Descends H b d := by
  unfold NoDrift at h
  push Not at h
  obtain ⟨v,hz,hn⟩ := h
  let w := (-plin b v) • v
  have he : pair H w w = 0 := by
    unfold w
    rw [pair_square,hz,mul_zero]
  refine ⟨w,(eventually_ne hn).mono fun x hx m => ?_⟩
  have a : 2 * eval x (plin b w) < 0 := by
    rw [show plin b w = -plin b v * plin b v from plin_scale _ _ _,eval_mul,eval_neg]
    nlinarith [sq_pos_of_ne_zero hx]
  simpa only [line_cost,he,eval_zero,mul_zero] using line_small 0 _ m (Or.inr ⟨rfl,a⟩)

theorem parameter (hs : ∀ i j, H i j = H j i) (hd : 0 < d) :
    Descends H b d ∨ Progressions H b d := by
  by_cases hp : PositiveTail H
  · by_cases hn : NoDrift H b
    · exact Or.inr (semidefinite hs hp hn hd)
    exact Or.inl (descent_drift hn)
  exact Or.inl (descent_negative hs hp hd)

theorem Descends.exclusive (h : Descends H b d) (hd : 0 < d) : ¬Progressions H b d := by
  rintro ⟨P,_,hP⟩
  obtain ⟨v,hv⟩ := h
  obtain ⟨x,hx,F,hF⟩ := (hv.and hP).exists
  obtain ⟨z,hz,_⟩ := hF x le_rfl (by simp)
  obtain ⟨t,ht⟩ := (hx (cost H b d x z)).exists
  exact ht.not_ge ((optimal_iff H b hd x z).mp hz _)

theorem progressions_iff (hs : ∀ i j, H i j = H j i) (hd : 0 < d) :
    Progressions H b d ↔ PositiveTail H ∧ NoDrift H b := by
  refine ⟨fun e => ⟨?_,?_⟩,fun h => semidefinite hs h.1 h.2 hd⟩
  · exact of_not_not fun bad => (descent_negative hs bad hd).exclusive hd e
  · exact of_not_not fun bad => (descent_drift bad).exclusive hd e

end Squares.One
