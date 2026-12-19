import CubicCentroid
import CubicChartSplit
import CubicEmbedded

/-! Intrinsic data of the marked tensor on a deep rational chart.
The kernel on the spatial hyperplane is preserved by the entire
infinitesimal symmetry algebra and by every summand projection. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι κ : Type}
namespace Marked
variable {f : Marked ι} {u v w : Space ι} {d : Split ι} {L P : Op ι}

def Null (f : Marked ι) (u v : Space ι) : Prop :=
  f.time v = 0 ∧ f.B u v v = 0

variable [Fintype ι]

structure Axis (f : Marked ι) (u : Space ι) : Prop where
  rat : f.Rational
  core : ∀ ⦃x⦄, f.time x = 0 → (∀ y z, f.time y = 0 → f.time z = 0 → f.B x y z = 0) → x = 0
  psd : f.PSD u
  hor : f.time u = 0
  flat : ∀ y, f.B u u y = 0
  cross : ∀ ⦃x y z⦄, f.Null u x → f.Null u y → f.time z = 0 → f.B x y z = 0
  irrational : ∀ ⦃x⦄, RatV x → f.Null u x → x = 0

namespace Axis

theorem faithful (h : f.Axis u) : f.Faithful :=
  fun _ ht hb => h.core ht fun y z _ _ => hb y z

theorem preserves (h : f.Axis u) (hl : f.Symmetry L) (hv : f.Null u v) :
    f.Null u (L v) := by
  have hh : f.Null u (L u) := by
    refine ⟨hl.1 _,?_⟩
    have hy := hl.2 u u (L u)
    rw [jet_apply,f.swap (L u) u,h.flat] at hy
    linarith only [hy]
  refine ⟨hl.1 _,?_⟩
  have hy := hl.2 u v (L v)
  rw [jet_apply,h.cross hh hv (hl.1 _),h.psd.kernel hv.2,zero_add,add_zero] at hy
  exact hy

theorem summand (h : f.Axis u) (hp : f.Factor P) (hv : f.Null u v) :
    f.Null u (P v) := by
  refine ⟨hp.time _,?_⟩
  rw [← hp.move, hp.last, hp.idem,h.psd.kernel hv.2]

theorem top (_h : f.Axis u) (hd : f.Separated d) (v) : f.Null u (d.A v) := by
  refine ⟨hd.a _,?_⟩
  rw [f.swap,hd.active,d.YA,map_zero]

/-- Positive definiteness on the quotient identifies the transverse kernel
of any separated pencil, including those obtained by a second separation. -/
theorem transverse (h : f.Axis u) (hd : f.Separated d) (hv : f.Null u v) :
    d.Y v = 0 := by
  have ht := h.summand hd.factor hv
  have hy : f.Null u (d.Y v) := by
    refine ⟨hd.y _,?_⟩
    have hh := h.psd.kernel ht.2 (d.Y v)
    rw [Split.block_apply,map_add,LinearMap.add_apply,h.psd.kernel (h.top hd v).2,zero_add] at hh
    exact hh
  apply h.faithful (hd.y _)
  intro x z
  have ha (x z) : f.B (d.Y v) (d.A x) z = 0 := by
    rw [f.swap,hd.active,d.YY]
    exact h.cross (h.top hd x) hy (hd.y _)
  rw [← d.decomp x,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,ha,hd.YN,
    add_zero,zero_add, f.swap' (d.Y v),← d.decomp z,map_add,map_add,
    LinearMap.add_apply,LinearMap.add_apply,ha,hd.YN,hd.YYY,add_zero,add_zero]

end Axis
end Marked

namespace Model
variable {p : Model ι κ} {y d z : Space ι} {v : Space (Option ι)}

theorem horizontal (ht : p.marked.time v = 0) : v = hor (spatial v) := by
  rw [marked_time] at ht
  simpa only [ht,zero_smul,zero_add] using pack_split v

variable [Fintype ι] [Fintype κ]

theorem Chart.null_iff (h : p.Chart y) (hf : p.EndFlag y d z) :
    p.marked.Null (hor d) v ↔ p.marked.time v = 0 ∧ spatial v ∈ p.W d := by
  apply and_congr_right
  intro ht
  have he : p.marked.B (hor d) v v = p.H d (spatial v) := by
    calc
      _ = p.marked.B (hor d) (hor (spatial v)) (hor (spatial v)) := by
        nth_rw 1 2 [horizontal ht]
      _ = _ := p.marked_hor ..
  rw [he]
  exact ⟨polar_psd (h.signs.psd hf.inside hf.dir), H_zero⟩

theorem Chart.axis (h : p.Chart y) (hf : p.EndFlag y d z) : p.marked.Axis (hor d) := by
  refine ⟨h.rational.marked,?_,h.psd hf hf.dir,rfl,hf.dir.2.marked,?_,?_⟩
  · intro x ht hb
    have hx : p.Rad (spatial x) := by
      intro a b
      have he := hb (hor a) (hor b) rfl rfl
      rw [horizontal ht,p.marked_hor] at he
      linarith only [he]
    rw [horizontal ht,h.regular _ hx,map_zero]
  · intro a b c ha hb hc
    rw [horizontal ha.1,horizontal hb.1,horizontal hc,p.marked_hor,
      h.signs.W_cross hf.inside hf.dir ((h.null_iff hf).mp ha).2
        ((h.null_iff hf).mp hb).2,mul_zero]
  · intro a ha hn
    have hw := ((h.null_iff hf).mp hn).2
    have hq := p.U_le d ((h.signs.flat_iff hf.inside hf.dir).mp hf.flat)
    have he (j : ι) (x) : p.B (spatial a) x (unitV j) = 0 :=
      h.free.shift hf.finite (l := (p.B (spatial a)).flip (unitV j))
        (fun i => h.rational.1 ha.spatial (unitV_zed i).rat (unitV_zed j).rat)
        (h.signs.W_cross hf.inside hf.dir hw hq _) x
    have hr : p.Rad (spatial a) := by
      intro x v
      rw [Form.expand]
      simp [he]
    rw [horizontal hn.1,h.regular _ hr,map_zero]

end Model
#print axioms Model.Chart.axis
end CubicMin
