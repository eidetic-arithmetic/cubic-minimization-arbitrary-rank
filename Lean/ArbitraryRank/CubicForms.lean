import CubicScale

/-! The polynomial and its return quadratics. The formulation permits lineality
and affine slices. Normals identically zero on a slice have been removed. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin

structure Model (ι κ : Type) where
  B : Trilin ι
  A : Bilin ι
  L : Form ι
  c : ℝ*
  wall : κ → Form ι
  swap : ∀ x y z, B x y z = B y x z
  swap' : ∀ x y z, B x y z = B x z y
  sym : ∀ x y, A x y = A y x
  realB : StdT B
  realA : StdB A
  realL : StdL L
  realc : Std c
  realW : ∀ j, StdL (wall j)

namespace Model
variable {ι κ : Type} (p : Model ι κ)
variable {d u v w x y z : Space ι} {s t : ℝ*}

def C (x : Space ι) : ℝ* := p.B x x x
def Q (x : Space ι) : ℝ* := p.A x x
def F (x : Space ι) : ℝ* := p.C x + p.Q x + p.L x + p.c
def H (d x : Space ι) : ℝ* := 3 * p.B d x x
def J (d x : Space ι) : ℝ* := 2 * p.A d x
def g (d x : Space ι) : ℝ* := p.H d x + p.J d x + p.L d

def K (x : Space ι) : Prop := ∀ j, 0 ≤ p.wall j x
def Inner (x : Space ι) : Prop := ∀ j, 0 < p.wall j x
def Deep (x : Space ι) : Prop := ∀ j, Huge (p.wall j x)
def Orth (u v : Space ι) : Prop := (∀ z, p.B u v z = 0) ∧ p.A u v = 0
def Dir (d : Space ι) : Prop := p.K d ∧ p.Orth d d

structure Signs : Prop where
  cubic : ∀ ⦃x⦄, p.K x → 0 ≤ p.C x
  quad : ∀ ⦃x⦄, p.K x → p.C x = 0 → 0 ≤ p.Q x
  hess : ∀ ⦃d⦄, StdV d → p.Dir d → ∀ ⦃x⦄, p.K x → 0 ≤ p.H d x
  cross : ∀ ⦃d⦄, StdV d → p.Dir d → ∀ ⦃x⦄, StdV x → p.K x → p.H d x = 0 → 0 ≤ p.J d x

def Returns (y : Space ι) : Prop := ∀ ⦃d⦄, StdV d → p.Dir d → 0 ≤ p.g d y

theorem rot (x y z : Space ι) : p.B x y z = p.B y z x := by
  rw [p.swap, p.swap' y]

theorem C_move (x v : Space ι) (t : ℝ*) :
    p.C (x + t • v) = p.C x + t * p.H v x + t^2 * p.H x v + t^3 * p.C v := by
  simp only [C, H, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, p.swap' x x v, p.swap x v x,
    p.swap' v x v]
  rw [p.rot v v x, p.swap v x v]
  ring

theorem Q_move (x v : Space ι) (t : ℝ*) :
    p.Q (x + t • v) = p.Q x + t * p.J v x + t^2 * p.Q v := by
  simp only [Q, J, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, p.sym x v]
  ring

theorem H_move (d x v : Space ι) (t : ℝ*) :
    p.H d (x + t • v) = p.H d x + t * (6 * p.B d x v) + t^2 * p.H d v := by
  simp only [H, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, p.swap' d v x]
  ring

theorem J_move (d x v : Space ι) (t : ℝ*) :
    p.J d (x + t • v) = p.J d x + t * p.J d v := by
  simp only [J, map_add, map_smul, smul_eq_mul]
  ring

theorem H_add (u v x : Space ι) : p.H (u + v) x = p.H u x + p.H v x := by
  simp only [H, map_add, LinearMap.add_apply, mul_add]
theorem J_add (u v x : Space ι) : p.J (u + v) x = p.J u x + p.J v x := by
  simp only [J, map_add, LinearMap.add_apply, mul_add]
theorem g_add (u v x : Space ι) : p.g (u + v) x = p.g u x + p.g v x := by
  rw [g, g, g, H_add, J_add, map_add]
  ring
theorem g_smul (v x : Space ι) (t : ℝ*) : p.g (t • v) x = t * p.g v x := by
  simp only [g, H, J, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring
theorem H_smul (d x : Space ι) (t : ℝ*) : p.H d (t • x) = t^2 * p.H d x := by
  simp only [H, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring
theorem J_smul (d x : Space ι) (t : ℝ*) : p.J d (t • x) = t * p.J d x := by
  simp only [J, map_smul, smul_eq_mul]
  ring
theorem C_smul (x : Space ι) (t : ℝ*) : p.C (t • x) = t^3 * p.C x := by
  simp only [C, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring
theorem Q_smul (x : Space ι) (t : ℝ*) : p.Q (t • x) = t^2 * p.Q x := by
  simp only [Q, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

variable {p}
theorem Orth.symm (h : p.Orth u v) : p.Orth v u :=
  ⟨fun z => (p.swap v u z).trans (h.1 z), (p.sym v u).trans h.2⟩
theorem Orth.zero_left : p.Orth 0 v := by simp [Orth]
theorem Orth.add (hu : p.Orth u w) (hv : p.Orth v w) : p.Orth (u + v) w := by
  simp [Orth, hu.1, hv.1, hu.2, hv.2]
theorem Orth.smul (hu : p.Orth u w) (s : ℝ*) : p.Orth (s • u) w := by
  simp [Orth, hu.1, hu.2]
theorem Orth.sub (hu : p.Orth u w) (hv : p.Orth v w) : p.Orth (u - v) w := by
  simp [Orth, hu.1, hv.1, hu.2, hv.2]
theorem Orth.H (h : p.Orth u v) : p.H u v = 0 := by simp [Model.H, h.1]
theorem Orth.J (h : p.Orth u v) : p.J u v = 0 := by simp [Model.J, h.2]
theorem Orth.H_move (h : p.Orth d v) (x : Space ι) (t : ℝ*) :
    p.H d (x + t • v) = p.H d x := by
  rw [Model.H_move, p.swap' d x, h.1, h.H]; ring
theorem Orth.J_move (h : p.Orth d v) (x : Space ι) (t : ℝ*) :
    p.J d (x + t • v) = p.J d x := by rw [Model.J_move, h.J]; ring
theorem Orth.g_move (h : p.Orth d v) (x : Space ι) (t : ℝ*) :
    p.g d (x + t • v) = p.g d x := by rw [g, h.H_move, h.J_move, g]
theorem Orth.C_move (h : p.Orth d d) (x : Space ι) (t : ℝ*) :
    p.C (x + t • d) = p.C x + t * p.H d x := by
  rw [Model.C_move, show p.H x d = 0 by rw [Model.H, p.rot x d d, h.1, mul_zero],
    show p.C d = 0 from h.1 d]
  ring
theorem Orth.F_move (h : p.Orth d d) (x : Space ι) (t : ℝ*) :
    p.F (x + t • d) = p.F x + t * p.g d x := by
  rw [F, h.C_move, Q_move, show p.Q d = 0 from h.2, map_add, map_smul, smul_eq_mul, g, F]
  ring
theorem Orth.F_back (h : p.Orth d d) (x : Space ι) (t : ℝ*) :
    p.F (x - t • d) = p.F x - t * p.g d x := by
  rw [sub_eq_add_neg, ← neg_smul, h.F_move]; ring

theorem K.zero : p.K 0 := by simp [K]
theorem K.add (hx : p.K x) (hy : p.K y) : p.K (x + y) := by
  intro j; rw [map_add]; exact add_nonneg (hx _) (hy _)
theorem K.smul (hx : p.K x) (hs : 0 ≤ s) : p.K (s • x) := by
  intro j; rw [map_smul, smul_eq_mul]; exact mul_nonneg hs (hx _)
theorem Inner.K (hx : p.Inner x) : p.K x := fun j => (hx j).le
theorem Deep.inner (hx : p.Deep x) : p.Inner x := fun j => (hx j).pos
theorem Deep.move (hx : p.Deep x) (hv : StdV v) : p.Deep (x + v) := by
  intro j; rw [map_add]; exact (hx j).add ((p.realW j hv).lim)
theorem Dir.zero : p.Dir 0 := ⟨K.zero, Orth.zero_left⟩
theorem Dir.add (hx : p.Dir x) (hy : p.Dir y) (h : p.Orth x y) : p.Dir (x + y) :=
  ⟨hx.1.add hy.1, (hx.2.add h.symm).symm.add (h.add hy.2).symm⟩

section Finite
variable [Fintype ι] {a b : Space ι} (p)
theorem nearC (hx : NearV x a) : Near (p.C x) (p.C a) := p.realB.eval hx hx hx
theorem nearQ (hx : NearV x a) : Near (p.Q x) (p.Q a) := p.realA.eval hx hx
theorem nearF (hx : NearV x a) : Near (p.F x) (p.F a) :=
  (((p.nearC hx).add (p.nearQ hx)).add (p.realL.eval hx)).add p.realc.near
theorem nearH (hu : NearV u b) (hx : NearV x a) : Near (p.H u x) (p.H b a) :=
  (Std.ofNat 3).near.mul (p.realB.eval hu hx hx)
theorem nearJ (hu : NearV u b) (hx : NearV x a) : Near (p.J u x) (p.J b a) :=
  (Std.ofNat 2).near.mul (p.realA.eval hu hx)

end Finite
end Model
end CubicMin
