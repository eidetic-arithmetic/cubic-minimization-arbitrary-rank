import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The rank-two cubic, with all slots indexed

The first data slot is the literal one. We work on its affine slice so that
the very same definitions with that slot set to zero give the quadratic part
in the free directions. The only other tests on a point are in 'On'.
-/

namespace Squares

inductive Entry (d : ℕ) where
  | one
  | digit (i : Fin d)
  | prod (i j : Fin d)
  deriving DecidableEq, Fintype

abbrev Row (d : ℕ) := Option (Fin d)

inductive Slot (d : ℕ) where
  | data (a : Entry d)
  | horner (i : Row d) (j : Fin d)
  | lift (a : Entry d)
  deriving DecidableEq, Fintype

inductive Report (d e : ℕ) where
  | small (a : Entry d)
  | step (i : Row d) (j : Fin d)
  | stepP (i : Row d) (j : Fin d)
  | lifted (a : Entry d)
  | liftedP (a : Entry d)
  | last (i : Row d)
  | lastP (i : Row d)
  | gate (j : Fin e)
  deriving DecidableEq, Fintype

structure Circuit (d e : ℕ) where
  input : Fin d
  coeff : Fin e → Entry d → ℤ

structure Table (d : ℕ) (R : Type) where
  v : Slot d → R
  p : Slot d → R
  u : Slot d → R
  q : Slot d → R
  w : Slot d → R

structure Point (d : ℕ) (R : Type) where
  x : R
  m : R
  t : R
  s : Table d R
  pad : Fin 4 → R

variable {d e : ℕ} {R : Type}

def top : Row d → Entry d
  | none => .one
  | some i => .digit i

def cell (i : Row d) (j : Fin d) : Entry d :=
  match i with
  | none => .digit j
  | some r => .prod r j

def pos (i : Row d) (j : ℕ) : Slot d :=
  if h : j < d then .horner i ⟨j,h⟩ else .data (top i)

@[simp] theorem pos_fin (i : Row d) (j : Fin d) :
    pos i j.val = .horner i j := by simp [pos]

@[simp] theorem pos_last (i : Row d) : pos i d = .data (top i) := by simp [pos]

variable [CommRing R]

def entries (a : Fin d → R) : Entry d → R
  | .one => 1
  | .digit i => a i
  | .prod i j => a i * a j

def Circuit.lin (C : Circuit d e) (z : Entry d → R) (j : Fin e) :=
  ∑ a, (C.coeff j a : R) * z a

def Circuit.Solves (C : Circuit d e) (n : ℤ) (a : Fin d → ℤ) : Prop :=
  a C.input = n ∧ ∀ j, C.lin (entries a) j = 0

def Circuit.Accepts (C : Circuit d e) (n : ℤ) : Prop := ∃ a, C.Solves n a

def small (z : Entry d → R) : Entry d → R
  | .one => 0
  | .digit i => z (.digit i)
  | .prod i j => z (.prod i j)

def step (v u : Slot d → R) (i : Row d) (j : Fin d) :=
  v (.horner i j) - v (.data (cell i j)) - u (pos i (j.val+1))

def Circuit.report (C : Circuit d e) (s : Table d R) : Report d e → R
  | .small a => small (fun k => s.v (.data k)) a
  | .step i j => step s.v s.u i j
  | .stepP i j => step s.p s.q i j
  | .lifted a => s.v (.lift a) - s.u (.data a)
  | .liftedP a => s.p (.lift a) - s.q (.data a)
  | .last i => s.v (pos i 0) - s.p (.data (top i))
  | .lastP i => s.p (.lift (top i)) - s.u (pos i 0)
  | .gate j => C.lin (fun a => s.v (.lift a)) j

def Circuit.moving (C : Circuit d e) (n : R) (s : Table d R) :=
  s.v (.lift (.digit C.input)) - n * s.v (.lift .one)

/-- Expanded cubic for the two columns of a single slot. -/
def guard (x m t v p u q w : R) :=
  t * (v^2+p^2) - 2*x*(u*v+q*p) - 2*m*(p*v+w*p) + u^2+p^2+q^2+w^2

theorem guard_eq (x m t v p u q w : R) :
    guard x m t v p u q w =
    (t - x^2 - m^2) * (v^2+p^2) +
    (p-m*v)^2 + (u-x*v)^2 + (q-x*p)^2 + (w-m*p)^2 := by
  unfold guard
  ring

def Point.col (z : Point d R) (i : Slot d) :=
  guard z.x z.m z.t (z.s.v i) (z.s.p i) (z.s.u i) (z.s.q i) (z.s.w i)

def padCost (p : Fin 4 → R) := ∑ i, p i ^ 2

def Circuit.core (C : Circuit d e) (z : Point d R) :=
  (∑ i, z.col i) + ∑ j, (C.report z.s j)^2

def Circuit.energy (C : Circuit d e) (n : R) (z : Point d R) :=
  C.core z + (C.moving n z.s)^2

/-- K is arbitrary. In the paper K = 32(d+1). The integral decoder works for K ≥ 6. -/
def Circuit.cubic (C : Circuit d e) (K n : R) (z : Point d R) :=
  K^2 * C.energy n z + padCost z.pad - z.x

theorem Circuit.one_square (C : Circuit d e) (K n : R) (z : Point d R) :
    C.cubic K n z = (K^2 * C.core z + padCost z.pad - z.x) +
      (K*z.s.v (.lift (.digit C.input)) - n*(K*z.s.v (.lift .one)))^2 := by
  unfold cubic energy moving
  ring

def Point.On [LE R] (z : Point d R) (boundary : Bool) : Prop :=
  z.s.v (.data .one) = 1 ∧ z.x^2 + z.m^2 ≤ z.t ∧
    (boundary = true → z.t = z.x^2 + z.m^2)

def Point.digits (z : Point d R) (i : Fin d) : R := z.s.v (.data (.digit i))

def Point.h (z : Point d R) (i : Row d) (j : ℕ) := z.s.v (pos i j)

def Circuit.Represents (C : Circuit d e) (A : ℕ → Prop) :=
  ∀ n : ℕ, A n ↔ C.Accepts (n : ℤ)

end Squares
