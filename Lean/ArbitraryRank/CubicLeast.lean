import CubicDepth

/-! Select an order of magnitude for the least transverse cost by
a finite minimum over ray weights. A standard vector sees only
weights at most that large, and every nonzero standard vector
sees at least one weight at least that large. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι : Type} {f : Marked ι} {d : Split ι} {P : Space ι → Prop}
  {v q x u a : Space ι} {r t : ℝ*}

structure LeastCost (f : Marked ι) (d : Split ι) (q : Space ι) (r : ℝ*) : Prop where
  huge : Huge r
  witness : ∃ v, StdV v ∧ v ≠ 0 ∧ d.Y v = v ∧ Lim (f.B q v v / r)
  bound : ∀ ⦃x⦄, Lim (f.B q x x) → ∀ i, Lim (r * (d.Y x i)^2)

namespace Decomposition
variable [Fintype ι] (b : Decomposition P q)

omit [Fintype ι] in
theorem sees (hc : Huge (f.B q v v)) :
    ∃ i, f.B (b.ray i) v v ≠ 0 ∧
      ∀ j, f.B (b.ray j) v v ≠ 0 → b.t j ≤ b.t i := by
  let s := Finset.univ.filter fun i => f.B (b.ray i) v v ≠ 0
  have hn : s.Nonempty := by
    by_contra he
    have hz : f.B q v v = 0 := by
      rw [b.expansion]
      apply Finset.sum_eq_zero
      intro i hi
      have h0 : f.B (b.ray i) v v = 0 := by
        by_contra hh
        exact he ⟨i,Finset.mem_filter.mpr ⟨hi,hh⟩⟩
      rw [h0,mul_zero]
    exact hc.not_lim (hz.symm ▸ Lim.zero)
  obtain ⟨i,hi,hm⟩ := s.exists_max_image b.t hn
  exact ⟨i,(Finset.mem_filter.mp hi).2,fun j hj => hm j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

omit [Fintype ι] in
theorem light (h : Directions f P a) (hf : f.Real)
    (hv : StdV v) (hp : 0 < r)
    (he : ∀ i, f.B (b.ray i) v v ≠ 0 → b.t i ≤ r) : Lim (f.B q v v / r) := by
  rw [b.expansion,div_eq_mul_inv,Finset.sum_mul]
  apply Lim.sum
  intro i _
  rw [← div_eq_mul_inv]
  by_cases hz : f.B (b.ray i) v v = 0
  · rw [hz,mul_zero,zero_div];exact Lim.zero
  rw [mul_div_right_comm]
  exact (Lim.one.of_le (div_nonneg (b.pos i).le hp.le) ((div_le_one hp).mpr (he i hz))).mul
    (hf.2 (h.alg (b.good i)).std hv hv).lim

theorem strong (h : Directions f P a) (hf : f.Real) (hr : d.Real) (hp : 0 < r)
    (he : ∀ ⦃v⦄, StdV v → v ≠ 0 → d.Y v = v →
      ∃ i, f.B (b.ray i) v v ≠ 0 ∧ r ≤ b.t i)
    (hc : Lim (f.B q (d.Y x) (d.Y x))) (k) : Lim (r * (d.Y x k)^2) := by
  by_cases hz : d.Y x = 0
  · simp only [hz,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero];exact Lim.zero
  obtain ⟨j,v,hn,hv,hj,-⟩ := normalize_nonzero hz
  have hy : d.Y v = v := by
    have hw := hr.2.eval hv
    rw [map_smul,d.YY] at hw
    exact funext fun i => (hw i).eq (hv i)
  obtain ⟨i,hi,ht⟩ := he hv.std
    (fun h0 => zero_ne_one ((congrFun h0 j).symm.trans hj)) hy
  have hs := hf.2.eval (h.alg (b.good i)).std.near hv hv
  have hm := (b.finite_cost h hc i).mul (hs.inv hi).lim
  have hne := hs.ne_zero hi
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hm hne
  have hz' : f.B (b.ray i) (d.Y x) (d.Y x) ≠ 0 := fun h0 =>
    hne (by simp only [h0,mul_zero])
  have hj' : Lim (b.t i * (d.Y x j)^2) := by
    convert hm using 1
    field_simp
  have hk := (hv k).lim
  change Lim ((d.Y x j)⁻¹ * d.Y x k) at hk
  have hk' : Lim (b.t i * (d.Y x k)^2) := by
    convert hj'.mul (hk.pow 2) using 1
    field_simp
  exact hk'.of_le (mul_nonneg hp.le (sq_nonneg _))
    (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
include b in
theorem least (h : Directions f P a) (ha : f.Axis u) (hq : Depth f P q u)
    (hd : f.Separated d) (hr : d.Real) (hn : d.block ≠ 0) :
    ∃ r, LeastCost f d q r := by
  classical
  let good (i : b.Ind) := ∃ v, StdV v ∧ v ≠ 0 ∧ d.Y v = v ∧
    ∀ j, f.B (b.ray j) v v ≠ 0 → b.t j ≤ b.t i
  let s := Finset.univ.filter good
  have hn' : s.Nonempty := by
    obtain ⟨v,hv,hv',hy⟩ := hd.test ha.faithful hr hn
    obtain ⟨i,-,hi⟩ := b.sees (hq.transverse ha hd hv hv' hy)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hv,hv',hy,hi⟩⟩
  obtain ⟨i,hi,hm⟩ := s.exists_min_image b.t hn'
  obtain ⟨v,hv,hv',hy,he⟩ := (Finset.mem_filter.mp hi).2
  have hl := b.light h ha.rat.real hv (b.pos i) he
  refine ⟨b.t i,?_,⟨v,hv,hv',hy,hl⟩,?_⟩
  · apply huge_of_nonneg (b.pos i).le
    intro hh
    have hw := hl.mul hh
    rw [div_mul_cancel₀ _ (b.pos i).ne'] at hw
    exact (hq.transverse ha hd hv hv' hy).not_lim hw
  intro x hx
  apply b.strong h ha.rat.real hr (b.pos i) _ (hx.of_le (hq.psd _)
    (hd.lower (ha.transverse hd hq.center) hq.psd _))
  intro w hw hw' hy'
  obtain ⟨j,hj,hh⟩ := b.sees (hq.transverse ha hd hw hw' hy')
  exact ⟨j,hj,hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,hw',hy',hh⟩)⟩

end Decomposition
#print axioms Decomposition.least
end CubicMin
