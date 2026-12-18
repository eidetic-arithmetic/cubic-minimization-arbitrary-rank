import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardEmit

/-! Expansion of a product of three affine rows in the optimizer's homogenized cubic array. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard


variable {ι κ : Type}

def substText (p : ι → Text κ) : Text ι → Text κ
  | .zero => .zero
  | .var i => p i
  | .add a b => substText p a + substText p b
  | .times k a => .times k (substText p a)

theorem read_subst (p : ι → Text κ) (x : Text ι) (v : κ → ℤ) :
    (substText p x).read v = x.read (fun i => (p i).read v) := by
  induction x <;> simp_all [substText,Text.read]

theorem mass_subst (p : ι → Text κ) (x : Text ι) (M : ℤ) (h : ∀ i, (p i).mass = M) :
    (substText p x).mass = x.mass * M := by
  induction x <;> simp_all [substText,Text.mass,mul_assoc,add_mul]

private theorem read_factor (p : ι → ℤ) (k : ℤ) (a : Text ι) :
    a.read (fun i => p i*k) = a.read p * k := by
  induction a <;> simp_all [Text.read,mul_assoc,add_mul]

def tri (a b c : Linear ι) : Cube ι :=
  substText (fun i => substText (fun j => c.rename (fun k => (i,j,k))) b) a

@[simp] theorem read_tri (a b c : Linear ι) (x : ι → ℤ) :
    (tri a b c).read (atCube x) =
      a.read (atOne x) * b.read (atOne x) * c.read (atOne x) := by
  have e (i j : Option ι) :
      (c.rename fun k => (i,j,k)).read (atCube x) =
        atOne x i * atOne x j * c.read (atOne x) := by
    rw [Text.read_rename, mul_comm (_ * _) (c.read _),← read_factor]
    exact congrArg (fun f => c.read f) (by funext k; simp only [atCube]; ring)
  have e' (i : Option ι) :
      (substText (fun j => c.rename (fun k => (i,j,k))) b).read (atCube x) =
        atOne x i*(b.read (atOne x)*c.read (atOne x)) := by
    simp only [read_subst,e]
    rw [mul_left_comm,← read_factor]
    exact congrArg (fun f => b.read f) (by funext j; ring)
  rw [tri,read_subst,mul_assoc,← read_factor]
  exact congrArg (fun f => a.read f) (funext e')

@[simp] theorem mass_tri (a b c : Linear ι) :
    (tri a b c).mass = a.mass * b.mass * c.mass := by
  rw [tri,mul_assoc]
  apply mass_subst
  intro i
  apply mass_subst
  intro j
  exact Text.mass_rename _ _

end CubicMin.Height
