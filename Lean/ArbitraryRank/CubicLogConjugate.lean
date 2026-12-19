import CubicPeakedUnit
import CubicRationalHull

/-! A rational relation between logarithms of absolute values of
nonzero real algebraic numbers continues to hold after applying any
one Galois element and then taking absolute values. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] {w : ι → K} {a : K}

def readings (w : ι → K) : Space ι := fun i => realH (lg (w i))

theorem reading_prod (hw : ∀ i, w i ≠ 0) (z : ι → ℤ) :
    ∑ i, readings w i * z i = realH (lg (∏ i, w i ^ z i)) := by
  rw [lg,map_prod,norm_prod,Real.log_prod,map_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [readings,map_zpow₀,norm_zpow,Real.log_zpow,map_mul,map_intCast,mul_comm]
    rfl
  · exact fun i _ => norm_ne_zero_iff.mpr ((map_ne_zero _).mpr (zpow_ne_zero _ (hw i)))

theorem read_zero (ha : a ≠ 0) (hr : cc a = a) (h : lg a = 0) (g : G) :
    lg (g a) = 0 := by
  have hn : ‖embed a‖ = 1 := by
    have hh := Real.exp_log (norm_pos_iff.mpr ((map_ne_zero embed).mpr ha))
    unfold lg at h
    rw [← hh,h,Real.exp_zero]
  have he : a * a = 1 := by
    apply emb_inj
    have hc : conj (embed a) = embed a := by rw [← cc_apply,hr]
    rw [map_mul,map_one,← hc]
    rw [hc,← show embed a * conj (embed a) = _ from congrArg (embed a * ·) hc,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,hn,one_pow,Complex.ofReal_one]
  have hg := congrArg (fun b => ‖embed (g b)‖) he
  rw [map_mul,map_mul,norm_mul,map_one,map_one,norm_one] at hg
  have hh : ‖embed (g a)‖ = 1 := by nlinarith [norm_nonneg (embed (g a))]
  rw [lg,hh,Real.log_one]

theorem reading_hull (hw : ∀ i, w i ≠ 0) (hr : ∀ i, cc (w i) = w i) (g : G) :
    readings (g ∘ w) ∈ hull (readings w) := by
  apply in_hull.mpr
  intro l hl he
  obtain ⟨t,ht,-,hz⟩ := hl.clear
  choose z h using hz
  have heq (v : ι → K) (hv : ∀ i, v i ≠ 0) :
      t * l (readings v) = realH (lg (∏ i, v i ^ z i)) := by
    change (t • l) (readings v) = _
    rw [Form.expand,← reading_prod hv]
    exact Finset.sum_congr rfl fun i _ => by rw [h i]
  have eq := heq w hw
  rw [he,mul_zero,← map_zero realH] at eq
  have hn : ∏ i, w i ^ z i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero (z i) (hw i)
  have hc : cc (∏ i, w i ^ z i) = ∏ i, w i ^ z i := by
    simp only [map_prod,map_zpow₀,hr]
  have hg := read_zero hn hc (realH.injective eq.symm) g
  rw [map_prod] at hg
  simp only [map_zpow₀] at hg
  have e := heq (g ∘ w) fun i => (map_ne_zero g).mpr (hw i)
  simp only [Function.comp_apply,hg,map_zero] at e
  exact (mul_eq_zero.mp e).resolve_left ht.ne'

#print axioms reading_hull
end CubicMin.Galois
