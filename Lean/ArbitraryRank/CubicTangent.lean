import CubicBalance

/-! The signed perturbations in a tight face survive after adding a fixed
multiple of the previous direction. Only the cubic needs to be differentiated. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin

variable {ι κ : Type} [Fintype ι]
variable {p : Model ι κ} {r s b c : ℝ*} {x w v h z d u : Space ι}

theorem Form.vanish {l : Form ι} (hl : StdL l) (hb : Std b) (hc : Std c)
    (hn : c ≠ 0) (h : ∀ ⦃v⦄, StdV v → 0 ≤ b + c * l v) : ∀ v, l v = 0 := by
  apply Form.eq_zero_of_std
  intro v hv
  by_contra ha
  have he := h (hv.smul ((hb.add Std.one).neg.div (hc.mul (hl hv))))
  rw [map_smul, smul_eq_mul, mul_left_comm, div_mul_cancel₀ _ (mul_ne_zero hn ha)] at he
  linarith

namespace Model

theorem cubic_slope (p : Model ι κ) (hr : Huge r) (hw : NearV w h)
    (hc : Lim (r * p.C w)) (hv : StdV v) :
    Near (r * p.C (w + r⁻¹ • v)) (sh (r * p.C w) + 3 * p.B h h v) := by
  have he : r * p.C (w + r⁻¹ • v) =
      r * p.C w + p.H v w + r⁻¹ * p.H w v + r⁻¹ ^ 2 * p.C v := by
    rw [p.C_move]
    have hn := hr.pos.ne'
    field_simp
  have ht : Tiny (r⁻¹ ^ 2) := by simpa using hr.inv.pow 2
  rw [he, ← p.rot v h h, ← H]
  simpa only [add_zero] using
    (((hc.near.add (p.nearH hv.near hw)).add (hr.inv.zero_mul
      (p.nearH hw hv.near).lim)).add (ht.zero_mul (p.nearC hv.near).lim))

theorem hess_slope (p : Model ι κ) (hr : Huge r) (hw : NearV w h)
    (hd : StdV d) (hc : Lim (r * p.H d w)) (hv : StdV v) :
    Near (r * p.H d (w + r⁻¹ • v)) (sh (r * p.H d w) + 6 * p.B d h v) := by
  have he : r * p.H d (w + r⁻¹ • v) =
      r * p.H d w + 6 * p.B d w v + r⁻¹ * p.H d v := by
    rw [p.H_move]
    have hn := hr.pos.ne'
    field_simp
  rw [he]
  simpa only [add_zero] using
    ((hc.near.add ((Std.ofNat 6).near.mul (p.realB.eval hd.near hw hv.near))).add
      (hr.inv.zero_mul (p.nearH hd.near hv.near).lim))

theorem cubic_tangent (hr : Huge r) (hw : NearV w h) (hc : Lim (r * p.C w))
    (hs : ∀ ⦃v⦄, StdV v → 0 ≤ p.C (w + r⁻¹ • v)) : ∀ v, p.B h h v = 0 := by
  apply Form.vanish (l := p.B h h) (fun _ hv => p.realB hw.std hw.std hv)
    (std_sh (r * p.C w)) (Std.ofNat 3) (by norm_num)
  intro v hv
  exact (p.cubic_slope hr hw hc hv).nonneg (mul_nonneg hr.pos.le (hs hv))

theorem hess_tangent (hr : Huge r) (hw : NearV w h) (hd : StdV d) (hc : Lim (r * p.H d w))
    (hs : ∀ ⦃v⦄, StdV v → 0 ≤ p.H d (w + r⁻¹ • v)) : ∀ v, p.B d h v = 0 := by
  apply Form.vanish (l := p.B d h) (fun _ hv => p.realB hd hw.std hv)
    (std_sh (r * p.H d w)) (Std.ofNat 6) (by norm_num)
  intro v hv
  exact (p.hess_slope hr hw hd hc hv).nonneg (mul_nonneg hr.pos.le (hs hv))

/-- A standard positive translation fitting all fixed perturbations. -/
theorem buffer [Fintype κ] (hd : StdV d) (hK : p.K d) (hr : Huge r)
    (hw : NearV (r⁻¹ • z) h) (ht : ∀ j, p.wall j d = 0 → Huge (p.wall j z)) :
    ∃ c, Std c ∧ 0 < c ∧ p.K (h + c • d) ∧
      ∀ ⦃v⦄, StdV v → p.K (r⁻¹ • z + c • d + r⁻¹ • v) := by
  let f := fun j => |(p.wall j h) / (p.wall j d)|
  let c := (∑ j, f j) + 1
  have hf (j) : 0 ≤ f j := abs_nonneg _
  have hc : Std c := (Std.sum (s := Finset.univ) (f := f) fun j _ =>
    (((p.realW j hw.std).div (p.realW j hd)).abs)).add Std.one
  have hk (j) (he : p.wall j d ≠ 0) : 0 < p.wall j (h + c • d) := by
    have hp := (hK j).lt_of_ne (Ne.symm he)
    have hi : f j ≤ ∑ i, f i := Finset.single_le_sum (f := f) (fun i _ => hf i) (Finset.mem_univ _)
    have hi' : -(p.wall j h) / p.wall j d < c := by
      rw [neg_div]
      exact lt_of_le_of_lt ((neg_le_abs _).trans hi) (lt_add_one _)
    rw [map_add, map_smul, smul_eq_mul]
    linarith only [(div_lt_iff₀ hp).mp hi']
  have move (v : Space ι) (hv : StdV v) : p.K (r⁻¹ • z + c • d + r⁻¹ • v) := by
    intro j
    by_cases he : p.wall j d = 0
    · simp only [map_add, map_smul, smul_eq_mul, he, mul_zero, add_zero]
      rw [← mul_add]
      exact mul_nonneg (inv_nonneg.mpr hr.pos.le) ((ht j he).add (p.realW j hv).lim).pos.le
    · have hn : NearV (r⁻¹ • z + c • d + r⁻¹ • v) (h + c • d) := by
        simpa only [zero_smul, add_zero] using (hw.add (hd.smul hc).near).add (hv.near.smul hr.inv)
      exact (((p.realW j).eval hn).pos (hk j he)).le
  refine ⟨c, hc, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => hf j) zero_lt_one, ?_, move⟩
  intro j
  have he : p.K (r⁻¹ • z + c • d) := by simpa using move _ StdV.zero
  exact ((p.realW j).eval (hw.add (hd.smul hc).near)).nonneg (he j)

end Model
end CubicMin
