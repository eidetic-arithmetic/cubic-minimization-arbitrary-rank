import CubicHomogeneous

/-! The centroid in marked coordinates. All summand projections,
including the affine translations encoded in their last columns, are
determined in the same time-zero endomorphism algebra. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι κ : Type} {f : Marked ι} {P Q L : Op ι} {d : Split ι}

def Split.block (d : Split ι) : Op ι := d.A + d.Y
theorem Split.block_apply (d : Split ι) (x : Space ι) : d.block x = d.A x + d.Y x := rfl
theorem Split.block_N (d : Split ι) (x : Space ι) : d.block x = x - d.N x := by
  rw [block_apply,Split.N_apply];abel
@[simp] theorem Split.blockA (d : Split ι) (x) : d.block (d.A x) = d.A x := by simp [block_apply]
@[simp] theorem Split.blockY (d : Split ι) (x) : d.block (d.Y x) = d.Y x := by simp [block_apply]
@[simp] theorem Split.Ablock (d : Split ι) (x) : d.A (d.block x) = d.A x := by simp [block_apply]
@[simp] theorem Split.Yblock (d : Split ι) (x) : d.Y (d.block x) = d.Y x := by simp [block_apply]
@[simp] theorem Split.block_block (d : Split ι) (x) : d.block (d.block x) = d.block x := by
  simp [block_apply]

namespace Marked

def Faithful (f : Marked ι) : Prop :=
  ∀ ⦃v⦄, f.time v = 0 → (∀ x y, f.B v x y = 0) → v = 0

structure Centroid (f : Marked ι) (P : Op ι) : Prop where
  time : ∀ x, f.time (P x) = 0
  move : ∀ x y z, f.B (P x) y z = f.B x (P y) z

structure Factor (f : Marked ι) (P : Op ι) : Prop extends Centroid f P where
  idem : ∀ x, P (P x) = P x

theorem Separated.factor (h : f.Separated d) : f.Factor d.block := by
  have hz (x y z) : f.B (d.block x) (d.N y) z = 0 := by
    simp only [Split.block_apply,map_add,LinearMap.add_apply,h.AN,h.YN,add_zero]
  refine ⟨⟨fun x => by rw [Split.block_apply,map_add,h.a,h.y,add_zero],?_⟩,d.block_block⟩
  intro x y z
  have ht (x y z) : f.B (d.block x) (d.block y) z = f.B (d.block x) y z := by
    rw [d.block_N y,map_sub,LinearMap.sub_apply,hz,sub_zero]
  rw [← ht,f.swap,ht,f.swap]

theorem Separated.symmetry (h : f.Separated d) : f.Symmetry d.E := by
  have hh := h.toAdmissible.symmetry
  refine ⟨hh.1,fun x y z => ?_⟩
  rw [jet_apply,h.exact_form,h.exact_form x,h.exact_form x]
  exact hh.2 x y z

namespace Centroid

theorem last (h : f.Centroid P) (x y z) : f.B (P x) y z = f.B x y (P z) := by
  rw [f.swap',h.move,f.swap' x]

theorem commute (h : f.Centroid P) (h' : f.Centroid Q) (hf : f.Faithful) (x) :
    P (Q x) = Q (P x) := by
  apply sub_eq_zero.mp
  apply hf
  · rw [map_sub,h.time,h'.time,sub_self]
  intro y z
  rw [map_sub,LinearMap.sub_apply,LinearMap.sub_apply,h.move,h'.last,
    h'.last (P x),h.move,sub_self]

theorem comp (h : f.Centroid P) (h' : f.Centroid Q) (hf : f.Faithful) :
    f.Centroid (P.comp Q) := by
  refine ⟨fun x => h.time _,fun x y z => ?_⟩
  simp only [LinearMap.comp_apply]
  rw [h.move,h'.move,h.commute h' hf]

theorem sub (h : f.Centroid P) (h' : f.Centroid Q) : f.Centroid (P-Q) := by
  constructor
  · intro x; simp [h.time,h'.time]
  · intro x y z; simp [h.move,h'.move]

theorem bracket (h : f.Centroid P) (hl : f.Symmetry L) :
    f.Centroid (L.comp P - P.comp L) := by
  refine ⟨fun x => by simp [hl.1,h.time],fun x y z => ?_⟩
  have hu := hl.2 (P x) y z
  have hv := hl.2 x (P y) z
  simp only [jet_apply,h.move,LinearMap.sub_apply,LinearMap.comp_apply,map_sub] at hu hv ⊢
  linarith only [hu,hv]

end Centroid

theorem Factor.invariant (h : f.Factor P) (hf : f.Faithful) (hl : f.Symmetry L) (x) :
    P (L x) = L (P x) := by
  have he (x) := h.commute (h.bracket hl) hf x
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,h.idem] at he
  have hh := he (P x)
  simp only [h.idem,sub_self,eq_comm (a := (0 : Space ι)),sub_eq_zero] at hh
  specialize he x
  rw [← hh,sub_self,sub_eq_zero] at he
  exact he.symm

end Marked

theorem Model.Regular.faithful {p : Model ι κ} (h : p.Regular) : p.marked.Faithful := by
  intro v hv hb
  have he : v = hor (spatial v) := by
    rw [Model.marked_time] at hv
    simpa only [hv,zero_smul,zero_add] using pack_split v
  have hr : p.Rad (spatial v) := by
    intro x y
    have hc := hb (hor x) (hor y)
    rw [he,p.marked_hor] at hc
    linarith only [hc]
  rw [he,h _ hr,map_zero]

#print axioms Marked.Factor.invariant
end CubicMin
