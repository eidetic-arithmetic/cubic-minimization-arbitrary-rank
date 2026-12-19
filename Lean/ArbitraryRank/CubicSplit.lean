import CubicConjugate

/-! The three weights +2, zero and −1 on linearized affine space. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin

structure Split (ι : Type) where
  A : Op ι
  Y : Op ι
  AA : ∀ x, A (A x) = A x
  YY : ∀ x, Y (Y x) = Y x
  AY : ∀ x, A (Y x) = 0
  YA : ∀ x, Y (A x) = 0

namespace Split
variable {ι : Type} (d : Split ι) {s t : ℝ*}

def N : Op ι := LinearMap.id - d.A - d.Y
def R : Op ι := LinearMap.id - d.A
def E : Op ι := (2 : ℝ*) • d.A - d.Y
def scale (s : ℝ*) : Op ι := s⁻¹ ^ 2 • d.A + d.N + s • d.Y

attribute [simp] AA YY AY YA

theorem N_apply (x : Space ι) : d.N x = x - d.A x - d.Y x := rfl
theorem R_apply (x : Space ι) : d.R x = x - d.A x := rfl
theorem E_apply (x : Space ι) : d.E x = (2 : ℝ*) • d.A x - d.Y x := rfl
theorem scale_apply (x : Space ι) (s : ℝ*) :
    d.scale s x = s⁻¹ ^ 2 • d.A x + d.N x + s • d.Y x := rfl

theorem decomp (x : Space ι) : d.A x + d.N x + d.Y x = x := by
  rw [N_apply,add_assoc,sub_add_cancel,add_sub_cancel]
theorem AR (x : Space ι) : d.A x + d.R x = x := by rw [R_apply,add_sub_cancel]

@[simp] theorem AN (x : Space ι) : d.A (d.N x) = 0 := by simp [N_apply]
@[simp] theorem NA (x : Space ι) : d.N (d.A x) = 0 := by simp [N_apply]
@[simp] theorem YN (x : Space ι) : d.Y (d.N x) = 0 := by simp [N_apply]
@[simp] theorem NY (x : Space ι) : d.N (d.Y x) = 0 := by simp [N_apply]
@[simp] theorem NN (x : Space ι) : d.N (d.N x) = d.N x := by rw [N_apply d (d.N x)];simp
@[simp] theorem YR (x : Space ι) : d.Y (d.R x) = d.Y x := by simp [R_apply]
@[simp] theorem RA (x : Space ι) : d.R (d.A x) = 0 := by simp [R_apply]
@[simp] theorem RN (x : Space ι) : d.R (d.N x) = d.N x := by rw [R_apply];simp
@[simp] theorem RY (x : Space ι) : d.R (d.Y x) = d.Y x := by simp [R_apply]

@[simp] theorem EA (x : Space ι) : d.E (d.A x) = (2 : ℝ*) • d.A x := by simp [E_apply]
@[simp] theorem EY (x : Space ι) : d.E (d.Y x) = -d.Y x := by simp [E_apply]
@[simp] theorem EN (x : Space ι) : d.E (d.N x) = 0 := by simp [E_apply]
@[simp] theorem AE (x : Space ι) : d.A (d.E x) = (2 : ℝ*) • d.A x := by simp [E_apply]
@[simp] theorem YE (x : Space ι) : d.Y (d.E x) = -d.Y x := by simp [E_apply]
@[simp] theorem NE (x : Space ι) : d.N (d.E x) = 0 := by simp [E_apply]

@[simp] theorem sA (x : Space ι) : d.scale s (d.A x) = s⁻¹ ^ 2 • d.A x := by simp [scale_apply]
@[simp] theorem sY (x : Space ι) : d.scale s (d.Y x) = s • d.Y x := by simp [scale_apply]
@[simp] theorem sN (x : Space ι) : d.scale s (d.N x) = d.N x := by simp [scale_apply]
@[simp] theorem As (x : Space ι) : d.A (d.scale s x) = s⁻¹ ^ 2 • d.A x := by simp [scale_apply]
@[simp] theorem Ys (x : Space ι) : d.Y (d.scale s x) = s • d.Y x := by simp [scale_apply]
@[simp] theorem Ns (x : Space ι) : d.N (d.scale s x) = d.N x := by simp [scale_apply]
theorem Rs (x : Space ι) : d.R (d.scale s x) = d.N x + s • d.Y x := by simp [scale_apply]

theorem scale_mul (x : Space ι) : d.scale s (d.scale t x) = d.scale (s*t) x := by
  rw [scale_apply,As,Ys,Ns,scale_apply,smul_smul,smul_smul,mul_inv,mul_pow]
theorem scale_one (x : Space ι) : d.scale 1 x = x := by simpa [scale_apply] using d.decomp x

def iso (hs : s ≠ 0) : IsoV ι ι := {
  d.scale s with
  invFun := d.scale s⁻¹
  left_inv := fun x => by
    change d.scale s⁻¹ (d.scale s x) = x
    rw [d.scale_mul,inv_mul_cancel₀ hs,d.scale_one]
  right_inv := fun x => by
    change d.scale s (d.scale s⁻¹ x) = x
    rw [d.scale_mul,mul_inv_cancel₀ hs,d.scale_one] }

theorem iso_apply (hs : s ≠ 0) (x : Space ι) : d.iso hs x = d.scale s x := rfl
theorem iso_symm (hs : s ≠ 0) (x : Space ι) : (d.iso hs).symm x = d.scale s⁻¹ x := rfl

def Real : Prop := StdMap d.A ∧ StdMap d.Y
variable {d}
theorem Real.N (h : d.Real) : StdMap d.N := (StdMap.id.sub h.1).sub h.2
theorem Real.R (h : d.Real) : StdMap d.R := StdMap.id.sub h.1
theorem Real.E (h : d.Real) : StdMap d.E := (h.1.smul (Std.ofNat 2)).sub h.2

theorem Real.small_R (h : d.Real) {x : Space ι} (hx : StdV x) (hs : Tiny s) :
    NearV (d.R (d.scale s x)) (d.N x) := by
  rw [d.Rs]
  simpa only [zero_smul,add_zero] using (h.N hx).near.add ((h.2 hx).near.smul hs)

end Split
end CubicMin
