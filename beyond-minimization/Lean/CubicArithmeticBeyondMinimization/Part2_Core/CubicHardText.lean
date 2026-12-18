import CubicArithmeticBeyondMinimization.Part2_Core.CubicInput
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Linear combinations of named monomials, their coefficient arrays and their coefficient bounds. -/

set_option autoImplicit false
namespace CubicMin.Hard


inductive Text (I : Type) where
  | zero
  | var (i : I)
  | add (a b : Text I)
  | times (c : ℤ) (a : Text I)

namespace Text

variable {I J : Type}

instance : Zero (Text I) := ⟨zero⟩
instance : Add (Text I) := ⟨add⟩
instance : Sub (Text I) := ⟨fun a b => add a (times (-1) b)⟩

def read (f : I → ℤ) : Text I → ℤ
  | .zero => 0
  | .var i => f i
  | .add a b => read f a + read f b
  | .times z a => z * read f a

def mass : Text I → ℤ
  | .zero => 0
  | .var _ => 1
  | .add a b => a.mass + b.mass
  | .times z a => |z| * a.mass

def rename (e : I → J) : Text I → Text J
  | .zero => .zero
  | .var i => .var (e i)
  | .add a b => .add (a.rename e) (b.rename e)
  | .times z a => .times z (a.rename e)

@[simp] theorem read_zero (f : I → ℤ) : read f 0 = 0 := rfl
@[simp] theorem read_var (f : I → ℤ) (i : I) : read f (.var i) = f i := rfl
@[simp] theorem read_add (f : I → ℤ) (a b : Text I) :
    read f (a+b) = read f a + read f b := rfl
@[simp] theorem read_sub (f : I → ℤ) (a b : Text I) :
    read f (a-b) = read f a - read f b := by
  change read f a + -1*read f b = _
  ring
@[simp] theorem read_times (f : I → ℤ) (z : ℤ) (a : Text I) :
    read f (times z a) = z * read f a := rfl
@[simp] theorem mass_zero : (0 : Text I).mass = 0 := rfl
@[simp] theorem mass_var (i : I) : (var i).mass = 1 := rfl
@[simp] theorem mass_add (a b : Text I) : (a+b).mass = a.mass + b.mass := rfl
@[simp] theorem mass_sub (a b : Text I) : (a-b).mass = a.mass + b.mass := by
  change a.mass + |(-1:ℤ)| * b.mass = _
  simp
@[simp] theorem mass_times (z : ℤ) (a : Text I) :
    (times z a).mass = |z| * a.mass := rfl

theorem mass_nonneg (a : Text I) : 0 ≤ a.mass := by
  induction a <;> rw [mass] <;> positivity

theorem read_bound (f : I → ℤ) (hf : ∀ i, |f i| ≤ 1) (a : Text I) :
    |a.read f| ≤ a.mass := by
  induction a with
  | zero => simp [read, mass]
  | var i => exact hf i
  | add a b ha hb => exact (abs_add_le _ _).trans (add_le_add ha hb)
  | times z a ha =>
    rw [read, mass, abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

theorem read_rename (a : Text I) (f : J → ℤ) (e : I → J) :
    (a.rename e).read f = a.read (fun i => f (e i)) := by
  induction a <;> simp_all only [read, rename]

@[simp] theorem mass_rename (a : Text I) (e : I → J) : (a.rename e).mass = a.mass := by
  induction a <;> simp_all only [mass, rename]

def coeff [DecidableEq I] (a : Text I) (i : I) := read (fun k => if i = k then 1 else 0) a

theorem coeff_bound [DecidableEq I] (a : Text I) (i : I) : |a.coeff i| ≤ a.mass := by
  apply read_bound
  intro j
  split <;> decide

theorem read_coeff [Fintype I] [DecidableEq I] (a : Text I) (f : I → ℤ) :
    (∑ i, a.coeff i * f i) = a.read f := by
  unfold coeff
  induction a with
  | zero => simp [read]
  | var i => simp [read]
  | add a b ha hb => simp only [read, add_mul, Finset.sum_add_distrib, ha, hb]
  | times z a ha => simp only [read, mul_assoc, ← Finset.mul_sum, ha]

def collect (f : J → Text I) : List J → Text I
  | [] => 0
  | j :: rest => f j + collect f rest

noncomputable def total [Fintype J] (f : J → Text I) : Text I :=
  collect f Finset.univ.toList

@[simp] theorem read_total [Fintype J] (f : J → Text I) (x : I → ℤ) :
    (total f).read x = ∑ j, (f j).read x := by
  have h (l : List J) : (collect f l).read x = (l.map (fun j => (f j).read x)).sum := by
    induction l <;> simp_all [collect]
  rw [total, h, Finset.sum_map_toList]

@[simp] theorem mass_total [Fintype J] (f : J → Text I) :
    (total f).mass = ∑ j, (f j).mass := by
  have h (l : List J) : (collect f l).mass = (l.map (fun j => (f j).mass)).sum := by
    induction l <;> simp_all [collect]
  rw [total, h, Finset.sum_map_toList]

end Text

end CubicMin.Hard
