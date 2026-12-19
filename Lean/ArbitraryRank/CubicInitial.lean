import CubicSplit

/-! Specialization at the largest growth scale. The part of weight zero
consists of one bilinear pencil of quadratic forms and a neutral tensor. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Marked
variable {ι : Type} {f : Marked ι} {d : Split ι} {s : ℝ*}

structure Admissible (f : Marked ι) (d : Split ι) : Prop where
  a : ∀ x, f.time (d.A x) = 0
  y : ∀ x, f.time (d.Y x) = 0
  active : ∀ x y z, f.B (d.A x) y z = f.B (d.A x) (d.Y y) (d.Y z)

def initial (f : Marked ι) (d : Split ι) : Marked ι where
  time := f.time
  B := triPull f.B d.A d.Y d.Y + triPull f.B d.Y d.A d.Y +
    triPull f.B d.Y d.Y d.A + triPull f.B d.N d.N d.N
  swap x y z := by
    simp only [LinearMap.add_apply,triPull_apply]
    rw [f.swap (d.A x) (d.Y y),f.swap (d.Y x) (d.A y),f.swap (d.Y x) (d.Y y),
      f.swap (d.N x) (d.N y),add_comm (f.B (d.Y y) (d.A x) (d.Y z))]
  swap' x y z := by
    simp only [LinearMap.add_apply,triPull_apply]
    rw [f.swap' (d.A x) (d.Y y),f.swap' (d.Y x) (d.A y),f.swap' (d.Y x) (d.Y y),
      f.swap' (d.N x) (d.N y)]
    ring

theorem initial_B (f : Marked ι) (d : Split ι) (x y z : Space ι) :
    (f.initial d).B x y z =
      f.B (d.A x) (d.Y y) (d.Y z) + f.B (d.Y x) (d.A y) (d.Y z) +
      f.B (d.Y x) (d.Y y) (d.A z) + f.B (d.N x) (d.N y) (d.N z) := rfl

theorem Real.initial (hf : f.Real) (hd : d.Real) : (f.initial d).Real :=
  ⟨hf.1,(((hf.2.pull hd.1 hd.2 hd.2).add (hf.2.pull hd.2 hd.1 hd.2)).add
    (hf.2.pull hd.2 hd.2 hd.1)).add (hf.2.pull hd.N hd.N hd.N)⟩

theorem Admissible.middle (h : f.Admissible d) (x y z : Space ι) :
    f.B x (d.A y) z = f.B (d.Y x) (d.A y) (d.Y z) := by
  rw [f.swap, h.active, f.swap (d.A y)]

theorem Admissible.last (h : f.Admissible d) (x y z : Space ι) :
    f.B x y (d.A z) = f.B (d.Y x) (d.Y y) (d.A z) := by
  rw [f.swap',h.middle,f.swap' (d.Y x)]

theorem Admissible.expand (h : f.Admissible d) (x y z : Space ι) :
    f.B x y z = f.B (d.A x) (d.Y y) (d.Y z) + f.B (d.Y x) (d.A y) (d.Y z) +
      f.B (d.Y x) (d.Y y) (d.A z) + f.B (d.R x) (d.R y) (d.R z) := by
  conv_lhs => rw [← d.AR x,map_add,LinearMap.add_apply,LinearMap.add_apply,h.active]
  conv_lhs => rhs; rw [← d.AR y,map_add,LinearMap.add_apply,h.middle,d.YR]
  conv_lhs => rhs; rhs; rw [← d.AR z,map_add,h.last,d.YR,d.YR]
  ring

theorem Admissible.time_scale (h : f.Admissible d) (s : ℝ*) (x : Space ι) :
    f.time (d.scale s x) = f.time x := by
  simp [Split.scale_apply,Split.N_apply,h.a,h.y]

theorem Admissible.specialize (h : f.Admissible d) (hn : s ≠ 0) (x y z : Space ι) :
    f.B (d.scale s x) (d.scale s y) (d.scale s z) =
      f.B (d.A x) (d.Y y) (d.Y z) + f.B (d.Y x) (d.A y) (d.Y z) +
      f.B (d.Y x) (d.Y y) (d.A z) +
      f.B (d.R (d.scale s x)) (d.R (d.scale s y)) (d.R (d.scale s z)) := by
  rw [h.expand]
  simp only [Split.As,Split.Ys,map_smul,LinearMap.smul_apply,smul_eq_mul]
  field_simp

theorem Admissible.symmetry (h : f.Admissible d) : (f.initial d).Symmetry d.E := by
  constructor
  · intro x
    change f.time (d.E x) = _
    simp [Split.E_apply,h.a,h.y]
  · intro x y z
    simp only [jet_apply,initial_B,Split.AE,Split.YE,Split.NE,map_smul,map_neg,map_zero,
      LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.zero_apply,smul_eq_mul]
    ring

theorem Admissible.limit [Fintype ι] (h : f.Admissible d) (hf : f.Real) (hd : d.Real)
    (hn : s ≠ 0) (ht : Tiny s) :
    Related Elim.spec (f.initial d) (f.pull (d.scale s)) := by
  constructor
  · intro i
    rw [pull_time,h.time_scale]
    exact (hf.1 (unitV_std _)).near
  · intro i j k
    rw [pull_B,h.specialize hn,initial_B]
    have hi := unitV_std i
    have hj := unitV_std j
    have hk := unitV_std k
    exact ((((hf.2 (hd.1 hi) (hd.2 hj) (hd.2 hk)).add
      (hf.2 (hd.2 hi) (hd.1 hj) (hd.2 hk))).add
      (hf.2 (hd.2 hi) (hd.2 hj) (hd.1 hk))).near).add
        (hf.2.eval (hd.small_R hi ht) (hd.small_R hj ht) (hd.small_R hk ht))

end CubicMin.Marked
