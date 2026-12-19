import Mathlib.Data.Fintype.Option
import Mathlib.Data.Rat.Floor
import Mathlib.Logic.Encodable.Pi
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The all-rank input and output

Each inequality has been multiplied by a positive common denominator.
The objective numerator uses one homogenizing coordinate and an
unsymmetrized coefficient array. All entries are signed integers.
-/

set_option autoImplicit false
namespace CubicMin

abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev Index (n : ℕ) := Option (Fin n)
abbrev Tensor (n : ℕ) := Index n → Index n → Index n → ℤ

structure Wall (n : ℕ) where
  normal : Vec n
  offset : ℤ

structure Input (n : ℕ) where
  walls : List (Wall n)
  coeff : Tensor n
  /-- The positive common denominator is stored minus one. -/
  denPred : ℕ

inductive Verdict (n : ℕ) where
  | empty
  | unbounded
  | optimal (point : Vec n) (value : ℚ)

variable {n : ℕ}

def liftPoint (x : Vec n) : Index n → ℤ
  | none => 1
  | some i => x i

def Wall.slack (w : Wall n) (x : Vec n) : ℤ :=
  w.offset + ∑ i, w.normal i * x i

namespace Input

variable (p : Input n)

def numerator (x : Vec n) : ℤ :=
  ∑ i, ∑ j, ∑ k, p.coeff i j k * liftPoint x i * liftPoint x j * liftPoint x k

def value (x : Vec n) : ℚ :=
  (p.numerator x : ℚ) / ((p.denPred + 1 : ℕ) : ℚ)

def feasible (x : Vec n) : Prop :=
  ∀ w ∈ p.walls, 0 ≤ w.slack x

def feasibleB (x : Vec n) : Bool :=
  p.walls.all fun w => decide (0 ≤ w.slack x)

theorem feasibleB_iff (x : Vec n) : p.feasibleB x = true ↔ p.feasible x := by
  simp [feasibleB, feasible]

theorem value_le (x y : Vec n) : p.value x ≤ p.value y ↔ p.numerator x ≤ p.numerator y := by
  have h : (0 : ℚ) < ((p.denPred + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos _
  rw [value, value, div_le_div_iff_of_pos_right h, Int.cast_le]

def bounded : Prop :=
  ∃ b : ℤ, ∀ x, p.feasible x → b ≤ p.numerator x

def reaches (z : ℤ) : Prop :=
  ∃ x, p.feasible x ∧ p.numerator x ≤ z

def escapes : Prop := ∀ b : ℚ, ∃ x, p.feasible x ∧ p.value x < b

theorem escapes_iff : p.escapes ↔ ¬p.bounded := by
  have hd : (0 : ℚ) < ((p.denPred + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos _
  constructor
  · rintro e ⟨m, hm⟩
    obtain ⟨x, hx, hl⟩ := e ((m : ℚ) / ((p.denPred + 1 : ℕ) : ℚ))
    exact hl.not_ge ((div_le_div_iff_of_pos_right hd).mpr (Int.cast_le.mpr (hm x hx)))
  · intro h b
    by_contra hz
    apply h
    refine ⟨⌊b * ((p.denPred + 1 : ℕ) : ℚ)⌋, fun x hx => ?_⟩
    have hv : b ≤ p.value x := le_of_not_gt fun ht => hz ⟨x, hx, ht⟩
    exact Int.cast_le.mp ((Int.floor_le _).trans ((le_div_iff₀ hd).mp hv))

def best (x : Vec n) : Prop :=
  p.feasible x ∧ ∀ y, p.feasible y → p.value x ≤ p.value y

def correct : Verdict n → Prop
  | .empty => ¬∃ x, p.feasible x
  | .unbounded => p.escapes
  | .optimal x a => p.best x ∧ a = p.value x

theorem best_iff (x : Vec n) :
    p.best x ↔ p.feasible x ∧ ¬p.reaches (p.numerator x - 1) := by
  simp [best, reaches, value_le, Int.le_sub_one_iff]

/-- Attainment on a fixed rational grid, including the zero-variable case. -/
theorem attained (hb : p.bounded) (h : ∃ x, p.feasible x) :
    ∃ x, p.best x := by
  obtain ⟨b, hb⟩ := hb
  let S : ℕ → Prop := fun m => ∃ x, p.feasible x ∧ p.numerator x = b + m
  have mem (x : Vec n) (hx : p.feasible x) : S (p.numerator x - b).toNat := by
    have := hb x hx
    exact ⟨x, hx, by omega⟩
  obtain ⟨y, hy⟩ := h
  have ne : ∃ m, S m := ⟨_, mem y hy⟩
  classical
  obtain ⟨x, hx, he⟩ := Nat.find_spec ne
  refine ⟨x, hx, ?_⟩
  intro z hz
  rw [value_le]
  have := Nat.find_min' ne (mem z hz)
  have := hb z hz
  omega

def flat : Input n := { p with coeff := fun _ _ _ => 0 }

@[simp] theorem flat_numerator (x : Vec n) : p.flat.numerator x = 0 := by
  simp [numerator, flat]

theorem flat_bounded : p.flat.bounded :=
  ⟨0, fun x _ => by simp⟩

theorem flat_reaches : p.flat.reaches 0 ↔ ∃ x, p.feasible x := by
  simp [reaches]
  rfl

end Input

#print axioms Input.attained
end CubicMin
