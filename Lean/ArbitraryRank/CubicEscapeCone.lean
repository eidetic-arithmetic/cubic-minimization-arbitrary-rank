import CubicQuadraticClosure

/-! Local certificates of escape are failures of the leading signs or
of a return inequality at a single ordinary lattice point. Conversely
these signs bound the objective below on every free deep point. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Model
open Filter
variable {ι κ : Type} {p : Model ι κ} {y d x : Space ι}

def response (p : Model ι κ) (hd : StdV d) : Model ι κ where
  B := 0
  A := (3:ℝ*) • p.B d
  L := (2:ℝ*) • p.A d
  c := p.L d
  wall := p.wall
  swap _ _ _ := rfl
  swap' _ _ _ := rfl
  sym x y := congrArg (fun z => (3:ℝ*) * z) (p.swap' d x y)
  realB := fun _ _ _ _ _ _ => Std.zero
  realA := fun _ _ hx hv => (Std.ofNat 3).mul (p.realB hd hx hv)
  realL := fun _ hx => (Std.ofNat 2).mul (p.realA hd hx)
  realc := p.realL hd
  realW := p.realW

theorem response_eval (hd : StdV d) : (p.response hd).F x = p.g d x := by
  change 0 + (3:ℝ*) * p.B d x x + 2 * p.A d x + p.L d = _
  rw [zero_add];rfl

def Leading (p : Model ι κ) : Prop :=
  ∀ ⦃x⦄, StdV x → p.K x → 0 ≤ p.C x ∧ (p.C x = 0 → 0 ≤ p.Q x)

structure NoDrop (p : Model ι κ) : Prop where
  leading : p.Leading
  lattice : ∀ ⦃m⦄, ZedV m → p.K m → p.Returns m

variable [Fintype ι] [Fintype κ]

theorem GridLower.noDrop (h : p.GridLower) (hi : p.IntegralWalls) : p.NoDrop :=
  ⟨fun _ => h.leading_std hi,fun _ => h.returns hi⟩

theorem Leading.all (h : p.Leading) (hk : p.K x) :
    0 ≤ p.C x ∧ (p.C x = 0 → 0 ≤ p.Q x) := by
  obtain ⟨u,hu⟩ := trackV x
  constructor
  · apply (p.trackC hu).nonneg.mpr
    filter_upwards [(p.trackK hu).mp hk] with n hn
    exact (h (hu.std n) hn).1
  · intro hc
    apply (p.trackQ hu).nonneg.mpr
    filter_upwards [(p.trackK hu).mp hk,(p.trackC hu).zero.mp hc] with n hn he
    exact (h (hu.std n) hn).2 he

omit [Fintype ι] [Fintype κ] in
theorem NoDrop.response (h : p.NoDrop) (hd : StdV d) (hd' : p.Dir d) :
    (p.response hd).GridPositive := by
  intro m hm hk
  rw [response_eval]
  exact h.lattice hm hk hd hd'

theorem NoDrop.signs (h : p.NoDrop) (hi : p.IntegralWalls) : p.Signs where
  cubic _ hk := (h.leading.all hk).1
  quad _ hk := (h.leading.all hk).2
  hess d hd hd' x hx := by
    have hr := (h.response hd hd').lower.leading (p := p.response hd) hi (x := x) hx
    exact hr.2 rfl
  cross d hd hd' x hx' hx hz := by
    let r := p.response hd
    have hr := (h.response hd hd').lower.returns (p := r) hi
      (y := 0) (fun _ => Zed.zero) K.zero
    have ht : r.Dir x := ⟨hx,fun _ => rfl,hz⟩
    have hn := hr hx' ht
    simp only [g,H,J,map_zero,mul_zero,zero_add] at hn
    exact hn

theorem NoDrop.returns (h : p.NoDrop) (hi : p.IntegralWalls)
    (hy : Free y) (hd : p.Deep y) : p.Returns y := by
  intro v hv hv'
  rw [← response_eval hv]
  exact (h.response hv hv').quadratic hi rfl hy hd

theorem NoDrop.cost (h : p.NoDrop) (hi : p.IntegralWalls)
    (hy : Free y) (hd : p.Deep y) : ¬Huge (-p.F y) := by
  intro ht
  obtain ⟨u,z,hz⟩ := boundary (h.signs hi) hd (h.returns hi hy hd) Lim.zero
    (neg_nonneg.mp ht.pos.le)
  exact (ht ((p.nearF hz.finite.near).lim.neg)).not_ge (neg_le_neg hz.sublevel)

#print axioms NoDrop.cost
end CubicMin.Model
