import CubicTransverse

/-! The normalized point is bounded. The proof uses a single
separation after the simultaneous scaling. Its hypothetical nonzero
summand would contain an entire block with a surviving standard test
vector. No induction on the number of scales is needed. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι β : Type} {f : Marked ι} {x y q a u : Space ι} {P : Space ι → Prop}

theorem Large.nonzero {d : Split ι} (h : Large f P q d) : d.block ≠ 0 := by
  obtain ⟨v,-,hn,he⟩ := h.witness
  intro hz
  have hh := d.Ablock v
  rw [hz,LinearMap.zero_apply,map_zero,he] at hh
  exact hn hh.symm

theorem Tube.error (hx : Tube f P x q) (h : Directions f P a) :
    Lim (f.B q (x-q) (x-q)) := by
  obtain ⟨b⟩ := hx.gen
  simp only [map_sub,LinearMap.sub_apply,f.swap' q x q,b.silent h,sub_zero]
  exact hx.cost

namespace Cover
variable [Fintype ι] [Fintype β] {c : Cover f β} {g : Op ι} {t r : Space β}
  {D : FrameBook ι}

omit [Fintype β] in
theorem targets (c : Cover f β) (h : Directions f P a) (ha : f.Axis u)
    (hq : Depth f P q u) (hc : Conic P q) :
    ∃ r : Space β, ∀ i, LeastCost f (c.d i) q (r i) := by
  obtain ⟨b⟩ := hc
  exact Classical.skolem.mp fun i => b.least h ha hq (c.sep i) (c.real i) (c.nz i)

theorem Action.tube (hg : c.Action g t) (ha : f.Axis u) (hu : StdV u)
    (h : Directions f P a) (hq : Depth f P q u) (hx : Tube f P x q)
    (hr : ∀ i, LeastCost f (c.d i) q (r i)) (ht : Fits r t) :
    Tube f (c.Rays P) (g x) (g q) := by
  refine ⟨hg.rays ha hq hx.gen,?_,by rw [hg.preserves];exact hx.cost⟩
  rw [← map_sub]
  exact hg.limited ha hu hr ht hx.finite (hx.error h)

theorem Action.witness (hg : c.Action g t) (ha : f.Axis u) (hq : f.Null u q)
    (hr : ∀ i, LeastCost f (c.d i) q (r i)) (ht : Fits r t) (i) :
    ∃ v, StdV v ∧ v ≠ 0 ∧ (c.d i).Y v = v ∧ Lim (f.B (g q) v v) := by
  obtain ⟨v,hv,hn,hy,hl⟩ := (hr i).witness
  refine ⟨v,hv,hn,hy,?_⟩
  have he (z) : f.B ((c.d i).block z) v v = f.B z v v := by
    rw [(c.sep i).factor.move]
    have hb := (c.d i).blockY v
    rw [hy] at hb
    rw [hb]
  rw [← he,hg.project ha hq,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,he]
  convert (ht i).1.mul hl using 1
  have hne := (hr i).huge.pos.ne'
  field_simp

theorem Action.bounded (hg : c.Action g t) (hc : c.Full)
    (ha : f.Axis u) (hu : StdV u) (h : Directions f P a) (hq : Depth f P q u)
    (hx : Tube f P x q) (hr : ∀ i, LeastCost f (c.d i) q (r i)) (ht : Fits r t)
    (hf : D.Trials (Tilted f (c.Rays P) (g x))) : LimV (g x) := by
  by_contra hn
  have hw := hg.tube ha hu h hq hx hr ht
  have hd := c.directions h
  obtain ⟨d,hb⟩ := hw.tilted ha.rat hd hn hf
  obtain ⟨s,hs,hl⟩ := hb.algebraic ha.rat ha.faithful hd.alg
  obtain ⟨i,hi⟩ := hc s hs hl.separated hl.nonzero
  obtain ⟨v,hv,hv',hy,he⟩ := hg.witness ha hq.center hr ht i
  have hh := hi ((c.d i).Y v)
  rw [Split.blockY,hy,Split.block_apply s,hl.zero hv he,add_zero] at hh
  have hz := ha.transverse (c.sep i) (ha.top hl.separated v)
  rw [hh,hy] at hz
  exact hv' hz

end Cover
#print axioms Cover.Action.bounded
end CubicMin
