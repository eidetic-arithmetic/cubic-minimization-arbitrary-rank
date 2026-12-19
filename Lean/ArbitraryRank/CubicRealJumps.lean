import CubicRealEnds

/-! Summing the local sign changes of a polynomial. Subtract the
accumulated jumps from its right sign to get a locally constant
function on the entire real line. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
open Polynomial Filter Topology
variable {p : ℝ[X]} {s : Finset ℝ}

def passed (p : ℝ[X]) (s : Finset ℝ) (x : ℝ) : ℝ :=
  ∑ t ∈ s, if t ≤ x then jump p t else 0

def earlier (p : ℝ[X]) (s : Finset ℝ) (x : ℝ) : ℝ :=
  ∑ t ∈ s, if t < x then jump p t else 0

theorem jump_at (h : ∀ x ∉ s, jump p x = 0) (x) :
    passed p s x - earlier p s x = jump p x := by
  rw [passed,earlier,← Finset.sum_sub_distrib]
  have he : (∑ t ∈ s, if t = x then jump p t else 0) = jump p x := by
    rw [Finset.sum_ite_eq']
    split
    · rfl
    · exact (h x (by assumption)).symm
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) he
  rcases lt_trichotomy t x with ht|ht|ht
  · simp [ht,ht.ne,ht.le]
  · simp [ht]
  · simp [ht.not_ge,ht.not_gt,ht.ne']

theorem correction (hp : p ≠ 0) (h : ∀ x ∉ s, jump p x = 0) :
    IsLocallyConstant (fun y => after p y - passed p s y) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hn := (eventually_eval_ne_zero_codiscrete hp).filter_mono (nhdsNE_le_codiscrete x)
  rw [← nhdsNE_sup_pure x,eventually_sup]
  refine ⟨?_,by simp⟩
  rw [← nhdsLT_sup_nhdsGT x,eventually_sup]
  constructor
  · have hT : ∀ᶠ y in 𝓝[<] x, ∀ t ∈ s, t ≤ y ↔ t < x := by
      rw [eventually_all_finset]
      intro t _
      rcases lt_or_ge t x with ht|ht
      · exact ((eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds).mono
          fun _ hy => iff_of_true hy.le ht
      · exact eventually_mem_nhdsWithin.mono fun _ hy =>
          iff_of_false (not_le_of_gt (lt_of_lt_of_le hy ht)) ht.not_gt
    filter_upwards [hn.filter_mono (nhdsLT_le_nhdsNE x),onLeft p x,hT] with y hy he ht
    have hc : passed p s y = earlier p s x :=
      Finset.sum_congr rfl fun t hm => by simp only [ht t hm]
    rw [after_eq hy,he,hc]
    have ha := jump_at h x
    unfold jump at ha
    linarith only [ha]
  · have hT : ∀ᶠ y in 𝓝[>] x, ∀ t ∈ s, t ≤ y ↔ t ≤ x := by
      rw [eventually_all_finset]
      intro t _
      rcases le_or_gt t x with ht|ht
      · exact eventually_mem_nhdsWithin.mono fun _ hy =>
          iff_of_true (ht.trans (le_of_lt hy)) ht
      · exact ((eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds).mono
          fun _ hy => iff_of_false hy.not_ge ht.not_ge
    filter_upwards [hn.filter_mono (nhdsGT_le_nhdsNE x),onRight p x,hT] with y hy he ht
    have hc : passed p s y = passed p s x :=
      Finset.sum_congr rfl fun t hm => by simp only [ht t hm]
    rw [after_eq hy,he,hc]

theorem sum_jumps (h : ∀ x ∉ s, jump p x = 0) :
    ∑ x ∈ s, jump p x = posEnd p - negEnd p := by
  by_cases hp : p = 0
  · simp [hp,posEnd,negEnd]
  have ha : ∀ᶠ x in atTop, ∀ t ∈ s, t ≤ x :=
    (eventually_all_finset s).mpr fun t _ => eventually_ge_atTop t
  have hb : ∀ᶠ x in atBot, ∀ t ∈ s, x < t :=
    (eventually_all_finset s).mpr fun t _ => eventually_lt_atBot t
  obtain ⟨x,hx,ht⟩ := ((onTop p).and ha).exists
  obtain ⟨y,hy,hu⟩ := ((onBot p).and hb).exists
  have ht' : p.eval x ≠ 0 := by
    intro he
    rw [he,sg_zero,posEnd] at hx
    rcases (leadingCoeff_ne_zero.mpr hp).lt_or_gt with hh|hh
    · rw [sg_neg hh] at hx;norm_num at hx
    · rw [sg_pos hh] at hx;norm_num at hx
  have hu' : p.eval y ≠ 0 := by
    intro he
    rw [he,sg_zero,negEnd,posEnd,leadingCoeff_comp (by simp)] at hy
    have hm := mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
      (pow_ne_zero p.natDegree (show (-X : ℝ[X]).leadingCoeff ≠ 0 by simp))
    rcases hm.lt_or_gt with hh|hh
    · rw [sg_neg hh] at hy;norm_num at hy
    · rw [sg_pos hh] at hy;norm_num at hy
  have hx' : passed p s x = ∑ t ∈ s, jump p t :=
    Finset.sum_congr rfl fun t hm => ite_eq_left (ht t hm)
  have hy' : passed p s y = 0 :=
    Finset.sum_eq_zero fun t hm => ite_eq_right (hu t hm).not_ge
  have he := (correction hp h).apply_eq_of_preconnectedSpace x y
  rw [hx',hy',after_eq ht',after_eq hu',hx,hy] at he
  linarith only [he]

#print axioms sum_jumps
end CubicMin.RealQE
