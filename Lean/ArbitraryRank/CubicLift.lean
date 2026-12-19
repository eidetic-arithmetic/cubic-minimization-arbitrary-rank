import CubicTangent

/-! Compatibility for the next direction, and descent of compatibility
from a sum to both of its summands. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Model
variable {ι κ : Type} {p : Model ι κ} {s r a : ℝ*} {d h y z u v : Space ι}

theorem Signs.pair (hs : p.Signs) (hd : StdV d) (hd' : p.Dir d)
    (hv : p.Dir v) (hu : p.K u) : 0 ≤ p.B d v u := by
  have he : p.H d v = 0 := by rw [H, p.rot d v v, hv.2.1, mul_zero]
  by_contra! h
  let t := -((p.H d u + 1) / (6 * p.B d v u))
  have hn : 6 * p.B d v u < 0 := mul_neg_of_pos_of_neg (by norm_num) h
  have ht : 0 ≤ t := neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos
    (add_nonneg (hs.hess hd hd' hu) zero_le_one) hn.le)
  have hz := hs.hess hd hd' (hu.add (hv.1.smul ht))
  rw [H_move, he, p.swap' d u v, show t * (6 * p.B d v u) =
    -(p.H d u + 1) by dsimp [t]; rw [neg_mul, div_mul_cancel₀ _ hn.ne]] at hz
  linarith only [hz]

theorem Signs.pairA (hs : p.Signs) (hd : StdV d) (hd' : p.Dir d)
    (hv : StdV v) (hv' : p.Dir v) : 0 ≤ p.A d v := by
  have hz := hs.cross hd hd' hv hv'.1 (by rw [H, p.rot d v v, hv'.2.1, mul_zero])
  rw [J] at hz; linarith

theorem Signs.split [Fintype ι] (hs : p.Signs) (hy : p.Deep y)
    (hd : StdV d) (hd' : p.Dir d) (hu : StdV u) (hu' : p.Dir u)
    (hv : StdV v) (hv' : p.Dir v) (h : p.Orth (d + u) v) : p.Orth d v ∧ p.Orth u v := by
  have onK (x) (hx : p.K x) : p.B d v x = 0 ∧ p.B u v x = 0 := by
    have he := h.1 x
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply] at he
    have h1 := hs.pair hd hd' hv' hx
    have h2 := hs.pair hu hu' hv' hx
    constructor <;> linarith
  have hA := h.2
  rw [map_add, LinearMap.add_apply] at hA
  have hdv := hs.pairA hd hd' hv hv'
  have huv := hs.pairA hu hu' hv hv'
  obtain ⟨hd0, hu0⟩ := onK _ hy.inner.K
  refine ⟨⟨Form.eq_zero_of_std (l := p.B d v) ?_, by linarith⟩,
    ⟨Form.eq_zero_of_std (l := p.B u v) ?_, by linarith⟩⟩
  · intro x hx
    simpa only [map_add, hd0, zero_add] using (onK _ (hy.move hx).inner.K).1
  · intro x hx
    simpa only [map_add, hu0, zero_add] using (onK _ (hy.move hx).inner.K).2

theorem lift_direction [Fintype ι] [Fintype κ] (hp : p.Signs)
    (hd : StdV d) (hd' : p.Dir d) (ha : Lim a) (pv : Pivot s z r h)
    (ht : ∀ j, p.wall j d = 0 → Huge (p.wall j z))
    (hg : 0 ≤ p.g d z) (he : p.F z + s * p.g d z ≤ a) :
    ∃ c, Std c ∧ 0 < c ∧ p.Dir (h + c • d) ∧ p.Orth d (h + c • d) ∧
      p.Orth d h ∧ p.Orth h h := by
  obtain ⟨c, hc, hc0, hK, hmove⟩ := buffer hd hd'.1 pv.large pv.direction ht
  have hw := pv.direction
  let w := r⁻¹ • z
  have hw' : NearV (w + c • d) (h + c • d) := hw.add (hd.smul hc).near
  have hK' : p.K (w + c • d) := by simpa [w] using hmove StdV.zero
  have hC := hp.cubic hK'
  have hH := hp.hess hd hd' hK'
  rw [hd'.2.C_move] at hC
  rw [hd'.2.H_move] at hH
  have hj (h0 : p.H d h = 0) : 0 ≤ p.J d h := by
    rw [← hd'.2.J_move h c]
    exact hp.cross hd hd' hw'.std hK ((hd'.2.H_move h c).trans h0)
  obtain ⟨-, hJ0, hHt, hQ, hCl, -⟩ :=
    balance_level hd ha hc pv.large pv.below hw hH hj hC hg he
  have hcL : Lim (r * p.C (w + c • d)) := by
    rw [hd'.2.C_move, mul_add, mul_left_comm r c]
    exact hCl.add (hc.lim.mul hHt.lim)
  have hhL : Lim (r * p.H d (w + c • d)) := by
    rw [hd'.2.H_move]; exact hHt.lim
  have hcT := cubic_tangent pv.large hw' hcL (fun _ hv => hp.cubic (hmove hv))
  have hhT := hess_tangent pv.large hw' hd hhL (fun _ hv => hp.hess hd hd' (hmove hv))
  have hA : p.A d h = 0 := by rw [J] at hJ0; linarith
  have hQ' : p.Q (h + c • d) = 0 := by
    apply le_antisymm _ (hp.quad hK (hcT _))
    simpa only [Q_move, hJ0, show p.Q d = 0 from hd'.2.2, mul_zero, add_zero] using hQ
  have hDE : p.Orth d (h + c • d) := ⟨hhT, by
    rw [map_add, map_smul, smul_eq_mul, hA, hd'.2.2, mul_zero, add_zero]⟩
  have hEE : p.Orth (h + c • d) (h + c • d) := ⟨hcT, hQ'⟩
  have hDH : p.Orth d h := by
    simpa using (hDE.symm.sub (hd'.2.smul c)).symm
  have hEH : p.Orth (h + c • d) h := by
    simpa using (hEE.sub (hDE.smul c)).symm
  exact ⟨c, hc, hc0, ⟨hK, hEE⟩, hDE, hDH, by simpa using hEH.sub (hDH.smul c)⟩

#print axioms lift_direction
end CubicMin.Model
