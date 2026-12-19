import CubicAction

/-! The tensor itself controls the condition number on each transverse
space. No choice of coordinates for a compact rotation group, and no
estimate for its entries, enters the real test. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι β : Type} {f : Marked ι} {d : Split ι} {x y q a u : Space ι} {s : ℝ*}
  {P : Space ι → Prop} [Fintype ι]

theorem Marked.Axis.limited (ha : f.Axis u) (hu : StdV u) (hd : f.Separated d)
    (hr : d.Real) (hx : Lim (f.B u (d.Y x) (d.Y x))) : LimV (d.Y x) := by
  by_cases hz : d.Y x = 0
  · rw [hz];exact StdV.zero.lim
  obtain ⟨j,v,hn,hv,hj,-⟩ := normalize_nonzero hz
  have hy : d.Y v = v := by
    have hw := hr.2.eval hv
    rw [map_smul,d.YY] at hw
    exact funext fun i => (hw i).eq (hv i)
  have he : f.B u v v ≠ 0 := by
    intro hh
    have hz' := ha.transverse hd (v := v) ⟨by rw [← hy,hd.y],hh⟩
    exact zero_ne_one ((congrFun (hy.symm.trans hz') j).symm.trans hj)
  have hs := ha.rat.real.2.eval hu.near hv hv
  have hm := hx.mul (hs.inv he).lim
  have hne := hs.ne_zero he
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hm hne
  have hz' : f.B u (d.Y x) (d.Y x) ≠ 0 := fun h0 =>
    hne (by simp only [h0,mul_zero])
  have hh : Lim ((d.Y x j)^2) := by
    convert hm using 1
    field_simp
  have hl : Lim (d.Y x j) := by
    apply (hh.add Lim.one).of_abs_le
    nlinarith [sq_nonneg (|d.Y x j| - 1),sq_abs (d.Y x j)]
  simpa only [smul_inv_smul₀ hn] using hv.lim.smul hl

theorem Marked.Real.weighted (hf : f.Real) (hu : StdV u)
    (hx : ∀ i, Lim (s * (x i)^2)) : Lim (s * f.B u x x) := by
  by_cases hz : x = 0
  · simp [hz,Lim.zero]
  obtain ⟨j,v,hn,hv,-⟩ := normalize_nonzero hz
  have hh := (hx j).mul (hf.2.eval hu.near hv hv).lim
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hh
  convert hh using 1
  field_simp

namespace Cover
variable [Fintype β] {c : Cover f β} {g : Op ι} {t r : Space β}

theorem Action.conformal (h : c.Action g t) (ha : f.Axis u) (i x) :
    t i * f.B u ((c.d i).Y (g x)) ((c.d i).Y (g x)) =
      f.B u ((c.d i).Y x) ((c.d i).Y x) := by
  have hn : f.Null u u := ⟨ha.hor,ha.flat _⟩
  rw [(c.sep i).cost (ha.transverse (c.sep i) hn),
    (c.sep i).cost (ha.transverse (c.sep i) hn),← h.preserves ((c.d i).block u) x x,
    h.block ha hn,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul]

theorem Action.limitedY (h : c.Action g t) (ha : f.Axis u) (hu : StdV u)
    (hr : ∀ i, LeastCost f (c.d i) q (r i)) (ht : Fits r t)
    (hx : Lim (f.B q x x)) (i) : LimV ((c.d i).Y (g x)) := by
  apply ha.limited hu (c.sep i) (c.real i)
  have hm := (ht i).2.mul (ha.rat.real.weighted hu ((hr i).bound hx))
  rw [← h.conformal ha] at hm
  convert hm using 1
  have hne := (hr i).huge.pos.ne'
  have hn := (h.pos i).ne'
  field_simp

theorem Action.limited (h : c.Action g t) (ha : f.Axis u) (hu : StdV u)
    (hr : ∀ i, LeastCost f (c.d i) q (r i)) (ht : Fits r t)
    (hl : LimV x) (hx : Lim (f.B q x x)) : LimV (g x) := by
  have hh (j) : LimV (c.piece j (g x)) := by
    cases j with
    | none =>
      rw [Cover.piece,h.right]
      exact ((c.alg_piece none).std.eval hl.near).lim
    | some i =>
      rw [Cover.piece,Split.block_apply,h.high']
      apply LimV.add _ (h.limitedY ha hu hr ht hx _)
      have he := (hr i).huge.inv.lim.mul (ht i).1
      rw [inv_mul_cancel_left₀ (hr i).huge.pos.ne'] at he
      exact ((c.real i).1.eval hl.near).lim.smul he
  intro k
  rw [← c.pieces (g x),Finset.sum_apply]
  exact Lim.sum fun j _ => hh j k

end Cover
#print axioms Cover.Action.limited
end CubicMin
