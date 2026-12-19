import CubicEmbedded

/-! The input uses a possibly unsymmetrized integer tensor. Its symmetric
polarization and all wall evaluations agree on the nose with the data
used by the search procedure. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {n : ℕ}

namespace Wall
variable (w : Wall n)

def form : Form (Fin n) := ∑ i, (w.normal i : ℝ*) • coord i
def atPoint (x : Space (Fin n)) : ℝ* := w.offset + w.form x

theorem form_apply (x : Space (Fin n)) : w.form x = ∑ i, (w.normal i : ℝ*) * x i := by
  simp [form,LinearMap.sum_apply]

theorem integral : IntL w.form := by
  intro j
  rw [form_apply]
  exact Zed.sum fun i _ => Zed.mul ⟨_,rfl⟩ (unitV_zed j i)

@[simp] theorem eval_int (x : Vec n) : w.atPoint (zvec x) = (w.slack x : ℝ*) := by
  simp only [atPoint,form_apply,slack,Int.cast_add,Int.cast_sum,Int.cast_mul,zvec]

theorem translate (a b : Space (Fin n)) :
    w.atPoint (a+b) = w.atPoint a + w.form b := by rw [atPoint,atPoint,map_add,add_assoc]

end Wall

namespace Input
variable (p : Input n)

def raw : Trilin (Index n) :=
  ∑ i, ∑ j, ∑ k, (coord i).smulRight
    ((coord j).smulRight ((p.coeff i j k : ℝ*) • coord k))

theorem raw_apply (x y z : Space (Index n)) :
    p.raw x y z = ∑ i, ∑ j, ∑ k, (p.coeff i j k : ℝ*) * x i * y j * z k := by
  simp only [raw,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    coord_apply,smul_eq_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  ring

theorem rat_raw {x y z : Space (Index n)} (hx : RatV x) (hy : RatV y) (hz : RatV z) :
    RatVal (p.raw x y z) := by
  rw [raw_apply]
  have h (i j k) : Zed (p.coeff i j k : ℝ*) := ⟨_,rfl⟩
  exact RatVal.sum fun i _ => RatVal.sum fun j _ => RatVal.sum fun k _ =>
    ((((h i j k).rat).mul (hx i)).mul (hy j)).mul (hz k)

def symm (x y z : Space (Index n)) : ℝ* :=
  (p.raw x y z + p.raw x z y + p.raw y x z + p.raw y z x + p.raw z x y + p.raw z y x) / 6

theorem swap (x y z : Space (Index n)) : p.symm x y z = p.symm y x z := by unfold symm;ring
theorem swap' (x y z : Space (Index n)) : p.symm x y z = p.symm x z y := by unfold symm;ring

def tensor : Marked (Index n) where
  time := coord none
  B := symmetricTri p.symm p.swap p.swap'
    (by
      intro x u y z
      simp only [symm,map_add,LinearMap.add_apply];ring)
    (by
      intro t x y z
      simp only [symm,map_smul,LinearMap.smul_apply,smul_eq_mul];ring)
  swap := p.swap
  swap' := p.swap'

theorem tensor_B (x y z : Space (Index n)) : p.tensor.B x y z = p.symm x y z := rfl

theorem tensor_rat : p.tensor.Rational := by
  refine ⟨fun i => (unitV_zed i).rat none,fun i j k => ?_⟩
  rw [tensor_B,symm]
  apply RatVal.div
  · have h (i j k : Index n) := p.rat_raw (unitV_zed i).rat (unitV_zed j).rat (unitV_zed k).rat
    exact (((((h i j k).add (h i k j)).add (h j i k)).add (h j k i)).add (h k i j)).add (h k j i)
  · exact ⟨6,by norm_num⟩

def eval (x : Space (Fin n)) := p.tensor.B (aff x) (aff x) (aff x)
def admissible (x : Space (Fin n)) := ∀ w ∈ p.walls, 0 ≤ w.atPoint x

theorem eval_raw (x : Space (Fin n)) : p.eval x = p.raw (aff x) (aff x) (aff x) := by
  rw [eval,tensor_B,symm];ring

theorem lift_zvec (x : Vec n) (i : Index n) : aff (zvec x) i = (liftPoint x i : ℝ*) := by
  cases i <;> simp [liftPoint,zvec]

@[simp] theorem eval_int (x : Vec n) : p.eval (zvec x) = (p.numerator x : ℝ*) := by
  simp only [eval_raw,raw_apply,lift_zvec,numerator,Int.cast_sum,Int.cast_mul]

@[simp] theorem admissible_int (x : Vec n) : p.admissible (zvec x) ↔ p.feasible x := by
  simp [admissible,feasible]

theorem reaches_iff (z : ℤ) :
    p.reaches z ↔ ∃ x, ZedV x ∧ p.admissible x ∧ p.eval x ≤ (z : ℝ*) := by
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨_,zvec_zed x,(p.admissible_int x).mpr hx, by rw [eval_int];exact Int.cast_le.mpr he⟩
  · rintro ⟨x,hx,ha,he⟩
    obtain ⟨u,rfl⟩ := hx.exact
    exact ⟨u,(p.admissible_int u).mp ha,Int.cast_le.mp (by rwa [eval_int] at he)⟩

theorem lower (h : p.bounded) :
    ∃ b, Std b ∧ ∀ ⦃x⦄, ZedV x → p.admissible x → b ≤ p.eval x := by
  obtain ⟨b,hb⟩ := h
  refine ⟨_,Std.int b,fun x hx ha => ?_⟩
  obtain ⟨u,rfl⟩ := hx.exact
  rw [eval_int]
  exact Int.cast_le.mpr (hb u ((p.admissible_int u).mp ha))

end Input
#print axioms Input.eval_int
#print axioms Input.reaches_iff
end CubicMin
