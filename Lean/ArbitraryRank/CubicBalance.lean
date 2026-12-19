import CubicForms

/-! Scalar argument at one level of a boundary flag. Only the lower
bound from the previous direction is retained. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin

theorem huge_flip {r x y : ℝ*} (hr : Huge r) (hn : Near x y) (hl : Lim (r * x)) :
    y = 0 := hn.eq (hr.cancel hl)

theorem balance {r a b h j q C H J Q : ℝ*} (hr : Huge r) (ha : Huge a)
    (hb : Std b) (hH : Near H h) (hJ : Near J j) (hQ : Near Q q)
    (hH0 : 0 ≤ H) (hj : h = 0 → 0 ≤ j) (hG : 0 ≤ r * H + J)
    (hC : 0 ≤ C + b * H)
    (hE : r * C + Q + a * (r * H + J) ≤ 0) :
    h = 0 ∧ j = 0 ∧ Tiny (r * H) ∧ q ≤ 0 ∧ Lim (r * C) ∧ 0 ≤ sh (r * C) := by
  let G := r * H + J
  let P := r * (C + b * H)
  let D := -(Q + b * J)
  have hD : Near D (-(q + b * j)) := (hQ.add (hb.near.mul hJ)).neg
  have hp : Huge (a - b) := ha.sub hb.lim
  have hg : 0 ≤ (a - b) * G := mul_nonneg hp.pos.le hG
  have hP : 0 ≤ P := mul_nonneg hr.pos.le hC
  have he : P + (a - b) * G ≤ D := by
    dsimp only [P, G, D]
    linarith only [hE]
  have ht : Tiny G := hp.cancel (hD.lim.of_le hg (by linarith only [he, hP]))
  have hn : Near (r * H) (-j) := by simpa [G] using ht.sub hJ
  have hh := huge_flip hr hH hn.lim
  have hj0 : j = 0 := le_antisymm (neg_nonneg.mp (hn.nonneg (mul_nonneg hr.pos.le hH0))) (hj hh)
  rw [hj0, neg_zero] at hn
  have hl : Lim P := hD.lim.of_le hP (by linarith only [he, hg])
  have hc : Near (r * C) (sh P) := by
    have heq : P - b * (r * H) = r * C := by dsimp [P]; ring
    simpa only [heq, mul_zero, sub_zero] using hl.near.sub (hb.near.mul hn)
  have hz := hl.near.le hD (by linarith only [he, hg])
  rw [hj0, mul_zero, add_zero] at hz
  have hp' := hl.near.nonneg hP
  exact ⟨hh, hj0, hn, by linarith only [hz, hp'], hc.lim, hc.part.symm ▸ hp'⟩

namespace Model
variable {ι κ : Type} {p : Model ι κ}
variable {s r c a : ℝ*} {w d h z : Space ι}

theorem scale_g (p : Model ι κ) (d z : Space ι) (hr : r ≠ 0) :
    r * p.H d (r⁻¹ • z) + (p.J d (r⁻¹ • z) + r⁻¹ * p.L d) = r⁻¹ * p.g d z := by
  rw [H_smul, J_smul, g]
  field_simp
  ring

theorem scale_F (p : Model ι κ) (z : Space ι) (a : ℝ*) (hr : r ≠ 0) :
    r * p.C (r⁻¹ • z) + (p.Q (r⁻¹ • z) + r⁻¹ * p.L (r⁻¹ • z) + r⁻¹ ^ 2 * (p.c - a)) =
      r⁻¹ ^ 2 * (p.F z - a) := by
  rw [C_smul, Q_smul, map_smul, smul_eq_mul, F]
  field_simp
  ring

theorem balance_level [Fintype ι] (hd : StdV d) (ha : Lim a) (hc : Std c)
    (hr : Huge r) (hs : Huge (s / r)) (hw : NearV (r⁻¹ • z) h)
    (hH : 0 ≤ p.H d (r⁻¹ • z)) (hj : p.H d h = 0 → 0 ≤ p.J d h)
    (hC : 0 ≤ p.C (r⁻¹ • z) + c * p.H d (r⁻¹ • z))
    (hg : 0 ≤ p.g d z) (he : p.F z + s * p.g d z ≤ a) :
    p.H d h = 0 ∧ p.J d h = 0 ∧ Tiny (r * p.H d (r⁻¹ • z)) ∧ p.Q h ≤ 0 ∧
    Lim (r * p.C (r⁻¹ • z)) ∧ 0 ≤ sh (r * p.C (r⁻¹ • z)) := by
  have hJ : Near (p.J d (r⁻¹ • z) + r⁻¹ * p.L d) (p.J d h) := by
    simpa only [add_zero] using (p.nearJ hd.near hw).add (hr.inv.zero_mul (p.realL hd).lim)
  have hQ : Near (p.Q (r⁻¹ • z) + r⁻¹ * p.L (r⁻¹ • z) + r⁻¹ ^ 2 * (p.c - a)) (p.Q h) := by
    have heps : Tiny (r⁻¹ ^ 2) := by simpa using hr.inv.pow 2
    simpa only [add_zero] using ((p.nearQ hw).add
      (hr.inv.zero_mul (p.realL.eval hw).lim)).add (heps.zero_mul (p.realc.lim.sub ha))
  refine balance hr hs hc (p.nearH hd.near hw) hJ hQ hH hj ?_ hC ?_
  · rw [scale_g p d z hr.pos.ne']
    exact mul_nonneg (inv_nonneg.mpr hr.pos.le) hg
  · rw [scale_F p z a hr.pos.ne', scale_g p d z hr.pos.ne']
    have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r⁻¹) (sub_nonpos.mpr he)
    rw [div_eq_mul_inv]; linarith only [hh]

end Model

#print axioms Model.balance_level
end CubicMin
