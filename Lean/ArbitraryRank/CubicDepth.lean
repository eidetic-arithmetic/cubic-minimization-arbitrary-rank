import CubicCover

/-! Divergence of every fixed nonzero transverse cost. On a deep
chart one can subtract any finite multiple of the selected inner
direction while retaining a positive polar form. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι κ : Type} {f : Marked ι} {q x a u v : Space ι} {d : Split ι}
  {P : Space ι → Prop}

/-- Divergence is only required away from the intrinsic singular space. -/
structure Depth (f : Marked ι) (P : Space ι → Prop) (q u : Space ι) : Prop where
  along : ∀ ⦃x⦄, P x → f.Null u x
  center : f.Null u q
  psd : f.PSD q
  deep : ∀ ⦃v⦄, StdV v → f.time v = 0 → ¬f.Null u v → Huge (f.B q v v)

theorem Marked.Separated.cost (h : f.Separated d) (hY : d.Y q = 0) (v) :
    f.B q (d.Y v) (d.Y v) = f.B (d.block q) v v := by
  rw [← d.blockY v,← h.factor.move,Split.blockY,Split.block_apply d q,hY,add_zero]
  exact (h.active q v v).symm

theorem Marked.Separated.lower (h : f.Separated d) (hY : d.Y q = 0)
    (hp : f.PSD q) (v) : f.B q (d.Y v) (d.Y v) ≤ f.B q v v := by
  rw [h.cost hY]
  have he := hp (v - d.block v)
  simp only [map_sub,LinearMap.sub_apply,← h.factor.move,← h.factor.last,
    Split.block_block] at he
  linarith only [he]

variable [Fintype ι]

theorem Marked.Separated.test (h : f.Separated d) (hf : f.Faithful) (hr : d.Real)
    (hn : d.block ≠ 0) : ∃ v, StdV v ∧ v ≠ 0 ∧ d.Y v = v := by
  by_contra! he
  have hz : d.Y = 0 := by
    apply MapV.ext_units
    intro i
    by_contra hi
    exact he _ (hr.2 (unitV_std i)) hi (d.YY _)
  apply hn
  ext x : 1
  rw [Split.block_apply,hz,LinearMap.zero_apply,add_zero]
  apply hf (h.a _)
  intro y z
  rw [h.active,hz,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

theorem Depth.transverse (h : Depth f P q u) (ha : f.Axis u) (hd : f.Separated d)
    (hv : StdV v) (hn : v ≠ 0) (hy : d.Y v = v) : Huge (f.B q v v) := by
  apply h.deep hv (hy ▸ hd.y v : f.time v = 0)
  intro he
  exact hn (hy.symm.trans (ha.transverse hd he))

namespace Model
variable [Fintype κ] {p : Model ι κ} {y z b : Space ι}

theorem Chart.depth (h : p.Chart y) (hf : p.EndFlag y b z) :
    Depth p.marked p.rays (hor (y-z)) (hor b) := by
  have hs : ∀ ⦃v⦄, p.Dir v → p.marked.Null (hor b) (hor v) := fun _ hv =>
    (h.null_iff hf).mpr ⟨rfl,p.U_le b ((h.signs.dir_iff hf.inside hf.dir).mp hv).2⟩
  refine ⟨?_,hs hf.shift,h.psd hf hf.shift,?_⟩
  · rintro _ ⟨v,hv,-,rfl⟩;exact hs hv
  intro v hv ht hn r hr
  have he := h.axis hf
  have hp : 0 < p.marked.B (hor b) v v :=
    (he.psd _).lt_of_ne fun e => hn ⟨ht,e.symm⟩
  let t := (r+1) / p.marked.B (hor b) v v
  have hl : Lim t := by
    rw [show t = _ from div_eq_mul_inv _ _]
    exact (hr.add Lim.one).mul (h.rational.marked.real.2 hf.real.hor hv hv).inv.lim
  have hd : p.Dir ((y-z) - t • b) := by
    apply (h.signs.dir_iff hf.inside hf.dir).mpr
    refine ⟨fun j => ?_,(p.U b).sub_mem ((h.signs.dir_iff hf.inside hf.dir).mp hf.shift).2
      ((p.U b).smul_mem t ((h.signs.dir_iff hf.inside hf.dir).mp hf.dir).2)⟩
    rw [map_sub,map_sub,map_smul,smul_eq_mul]
    exact (((h.deep j).sub ((p.realW j).eval hf.finite.near).lim).sub
      (hl.mul (p.realW j hf.real).lim)).pos.le
  have hh := h.psd hf hd v
  rw [map_sub,map_smul,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hh
  have hh' : t * p.marked.B (hor b) v v = r+1 := div_mul_cancel₀ _ hp.ne'
  linarith only [hh,hh']

end Model
#print axioms Model.Chart.depth
end CubicMin
