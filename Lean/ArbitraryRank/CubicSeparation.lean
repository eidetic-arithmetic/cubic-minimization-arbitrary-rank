import CubicDiagonal

/-! An exact splitting theorem from the comparison in a single frame. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Marked
variable {ι κ : Type} {d : Split ι} {f : Marked ι}

structure Separated (f : Marked ι) (d : Split ι) : Prop extends Admissible f d where
  AN : ∀ x y z, f.B (d.A x) (d.N y) z = 0
  YN : ∀ x y z, f.B (d.Y x) (d.N y) z = 0
  YYY : ∀ x y z, f.B (d.Y x) (d.Y y) (d.Y z) = 0
  exact_form : ∀ x y z, f.B x y z = (f.initial d).B x y z

theorem Symmetry.kill {x y : Space ι} {a b : ℝ*} (h : f.Symmetry d.E)
    (hx : d.E x = a • x) (hy : d.E y = b • y)
    (hp : a+b+2 ≠ 0) (hn : a+b ≠ 0) (hm : a+b-1 ≠ 0) (z : Space ι) :
    f.B x y z = 0 := by
  have he (w : Space ι) : (a+b) * f.B x y w + f.B x y (d.E w) = 0 := by
    have ht := h.2 x y w
    rw [jet_apply,hx,hy] at ht
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at ht
    rwa [add_mul]
  have h1 : f.B x y (d.A z) = 0 := by
    apply (mul_eq_zero.mp (show (a+b+2)*f.B x y (d.A z) = 0 from ?_)).resolve_left hp
    simpa only [Split.EA,map_smul,smul_eq_mul,add_mul] using he (d.A z)
  have h2 : f.B x y (d.N z) = 0 := by
    have ht := he (d.N z)
    rw [Split.EN,map_zero,add_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left hn
  have h3 : f.B x y (d.Y z) = 0 := by
    apply (mul_eq_zero.mp (show (a+b-1)*f.B x y (d.Y z) = 0 from ?_)).resolve_left hm
    rw [sub_mul,one_mul,sub_eq_add_neg]
    simpa only [Split.EY,map_neg] using he (d.Y z)
  rw [← d.decomp z,map_add,map_add,h1,h2,h3,add_zero,add_zero]

theorem Symmetry.separated (h : f.Symmetry d.E) : f.Separated d := by
  have aa (x y z) : f.B (d.A x) (d.A y) z = 0 :=
    h.kill (d.EA x) (d.EA y) (by norm_num) (by norm_num) (by norm_num) z
  have hn (y) : d.E (d.N y) = (0 : ℝ*) • d.N y := by simp
  have hy (x) : d.E (d.Y x) = (-1 : ℝ*) • d.Y x := by simp
  have an (x y z) : f.B (d.A x) (d.N y) z = 0 :=
    h.kill (d.EA x) (hn y) (by norm_num) (by norm_num) (by norm_num) z
  have yn (x y z) : f.B (d.Y x) (d.N y) z = 0 :=
    h.kill (hy x) (hn y) (by norm_num) (by norm_num) (by norm_num) z
  have yyy (x y z) : f.B (d.Y x) (d.Y y) (d.Y z) = 0 := by
    have hs := h.2 (d.Y x) (d.Y y) (d.Y z)
    simp only [jet_apply,Split.EY,map_neg,LinearMap.neg_apply] at hs
    linarith only [hs]
  have ah (x y z) : f.B (d.A x) y z = f.B (d.A x) (d.Y y) z := by
    conv_lhs => rw [← d.decomp y,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,aa,an,
      add_zero,zero_add]
  have ha : f.Admissible d := by
    constructor
    · intro x
      have ht := h.1 (d.A x)
      rw [Split.EA,map_smul,smul_eq_mul] at ht;linarith only [ht]
    · intro x
      simpa using h.1 (d.Y x)
    · intro x y z
      rw [ah,f.swap',ah x z, f.swap' (d.A x) (d.Y z)]
  refine ⟨ha,an,yn,yyy,?_⟩
  intro x y z
  have hr (x : Space ι) : d.R x = d.N x + d.Y x := by rw [Split.N_apply,sub_add_cancel,Split.R_apply]
  have hh (x y z) : f.B (d.Y x) (d.R y) (d.R z) = 0 := by
    rw [hr y,map_add,LinearMap.add_apply,yn,zero_add,hr z,map_add,yyy,add_zero,
      f.swap' (d.Y x), yn]
  have h1 (x y z) : f.B (d.N x) (d.Y y) z = 0 := by rw [f.swap, yn]
  have h2 (x y z) : f.B (d.N x) y (d.Y z) = 0 := by rw [f.swap',h1]
  rw [ha.expand,initial_B,hr x,map_add,LinearMap.add_apply,LinearMap.add_apply,
    hh,add_zero,hr y,map_add,LinearMap.add_apply,h1,add_zero,hr z,map_add,h2,add_zero]

theorem Separated.scaling (h : f.Separated d) {s : ℝ*} (hs : s ≠ 0) :
    Change f f (d.iso hs) := by
  constructor
  · exact h.toAdmissible.time_scale s
  · intro x y z
    simp only [Split.iso_apply]
    rw [h.exact_form,h.exact_form x,initial_B,initial_B]
    simp only [Split.As,Split.Ys,Split.Ns,map_smul,LinearMap.smul_apply,smul_eq_mul]
    field_simp

structure Alignment (d d' : Split ι) : Prop where
  high : ∀ x, d.A (d'.A x) = d'.A x
  high' : ∀ x, d'.A (d.A x) = d.A x
  low : ∀ x, d.Y (d'.Y x) = d.Y x
  low' : ∀ x, d'.Y (d.Y x) = d'.Y x

/-- Exact splitting. The leading longitudinal space and the kernel
of the transverse projection agree with their original counterparts. -/
theorem frame_separates [Fintype ι] [Fintype κ] {G : Grid} {T : ℝ*}
    (hf : f.Real) (hd : d.Real) (ha : f.Admissible d) (e : IsoV κ ι)
    (hT : Huge T) (h : Related (G.Match T)
      (f.pull e.toLinearMap) ((f.initial d).pull e.toLinearMap)) :
    ∃ d' : Split ι, d'.Real ∧ Alignment d d' ∧ f.Separated d' := by
  obtain ⟨D,hD,hs,ht⟩ := frame_lift hf hd ha e hT h
  refine ⟨ht.split,ht.split_real hD,⟨ht.same_A,ht.fix_A,ht.same_Y,ht.fix_Y⟩,?_⟩
  apply Symmetry.separated
  rwa [ht.split_E]

#print axioms frame_separates
end CubicMin.Marked
