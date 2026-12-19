import CubicMatrix

/-! Trilinear forms and linear substitution in homogeneous coordinates. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin

variable {ι κ η : Type}

def triPull (B : Trilin ι) (P Q R : MapV κ ι) : Trilin κ where
  toFun x := {
    toFun := fun y => (B (P x) (Q y)).comp R
    map_add' := by
      intro u v; apply LinearMap.ext; intro w; simp
    map_smul' := by
      intro t u; apply LinearMap.ext; intro w; simp }
  map_add' := by
    intro x y; apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
    simp
  map_smul' := by
    intro t x; apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
    simp

@[simp] theorem triPull_apply (B : Trilin ι) (P Q R : MapV κ ι) (x y z : Space κ) :
    triPull B P Q R x y z = B (P x) (Q y) (R z) := rfl

theorem Trilin.expand [Fintype ι] (B : Trilin ι) (x y z : Space ι) :
    B x y z = ∑ k, ∑ j, ∑ i, z k * (y j * (x i * B (unitV i) (unitV j) (unitV k))) := by
  conv_lhs => rw [← unitV_sum x, ← unitV_sum y, ← unitV_sum z]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum]

theorem Trilin.ext_units [Fintype ι] {B A : Trilin ι}
    (h : ∀ i j k, B (unitV i) (unitV j) (unitV k) = A (unitV i) (unitV j) (unitV k)) :
    B = A := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
  rw [Trilin.expand B,Trilin.expand A]
  simp only [h]

theorem Trilin.ext_std [Fintype ι] {B A : Trilin ι}
    (h : ∀ ⦃x y z⦄, StdV x → StdV y → StdV z → B x y z = A x y z) :
    B = A := Trilin.ext_units fun i j k => h (unitV_std i) (unitV_std j) (unitV_std k)

theorem Trilin.vanish [Fintype ι] {B : Trilin ι}
    (h : ∀ i j k, B (unitV i) (unitV j) (unitV k) = 0) : ∀ x y z, B x y z = 0 := by
  have he : B = 0 := Trilin.ext_units h
  subst B
  intros; rfl

theorem StdT.pull {B : Trilin ι} {P Q R : MapV κ ι} (hB : StdT B)
    (hP : StdMap P) (hQ : StdMap Q) (hR : StdMap R) : StdT (triPull B P Q R) :=
  fun _ _ _ hx hy hz => hB (hP hx) (hQ hy) (hR hz)

theorem StdT.add {A B : Trilin ι} (hA : StdT A) (hB : StdT B) : StdT (A+B) :=
  fun _ _ _ hx hy hz => (hA hx hy hz).add (hB hx hy hz)

theorem StdMap.comp {P : MapV κ ι} {Q : MapV η κ} (hp : StdMap P) (hq : StdMap Q) :
    StdMap (P.comp Q) := fun _ hx => hp (hq hx)
theorem StdMap.id : StdMap (LinearMap.id : Op ι) := fun _ hx => hx
theorem StdMap.add {P Q : MapV κ ι} (hp : StdMap P) (hq : StdMap Q) :
    StdMap (P+Q) := fun _ hx => (hp hx).add (hq hx)
theorem StdMap.sub {P Q : MapV κ ι} (hp : StdMap P) (hq : StdMap Q) :
    StdMap (P-Q) := fun _ hx => (hp hx).sub (hq hx)
theorem StdMap.smul {P : MapV κ ι} {t : ℝ*} (hp : StdMap P) (ht : Std t) :
    StdMap (t • P) := fun _ hx => (hp hx).smul ht

/-- An affine cubic expressed by its homogenization and time coordinate. -/
structure Marked (ι : Type) where
  time : Form ι
  B : Trilin ι
  swap : ∀ x y z, B x y z = B y x z
  swap' : ∀ x y z, B x y z = B x z y

namespace Marked
variable (f : Marked ι)

def pull (P : MapV κ ι) : Marked κ where
  time := f.time.comp P
  B := triPull f.B P P P
  swap _ _ _ := f.swap ..
  swap' _ _ _ := f.swap' ..

@[simp] theorem pull_time (P : MapV κ ι) (x : Space κ) : (f.pull P).time x = f.time (P x) := rfl
@[simp] theorem pull_B (P : MapV κ ι) (x y z : Space κ) :
    (f.pull P).B x y z = f.B (P x) (P y) (P z) := rfl

def Real : Prop := StdL f.time ∧ StdT f.B
theorem Real.pull {f : Marked ι} (hf : f.Real) {P : MapV κ ι} (hp : StdMap P) : (f.pull P).Real :=
  ⟨fun _ hx => hf.1 (hp hx),hf.2.pull hp hp hp⟩

def jet (D : Op ι) : Trilin ι :=
  triPull f.B D LinearMap.id LinearMap.id + triPull f.B LinearMap.id D LinearMap.id +
    triPull f.B LinearMap.id LinearMap.id D

theorem jet_apply (D : Op ι) (x y z : Space ι) :
    f.jet D x y z = f.B (D x) y z + f.B x (D y) z + f.B x y (D z) := rfl

def Symmetry (D : Op ι) : Prop :=
  (∀ x, f.time (D x) = 0) ∧ ∀ x y z, f.jet D x y z = 0

end Marked
end CubicMin
