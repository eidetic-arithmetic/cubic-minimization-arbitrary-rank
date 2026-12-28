import Squares.CompileReadings

/-!
The full finite cost for the original two-guard construction. Each column has
its own two independent table entries, including each auxiliary p column.
The constant slot is fixed by 'On'. The other coordinates are unrestricted.
-/
noncomputable section
namespace Squares.Digits

inductive Column (d D N : ℕ)
  | grid (i j : Fin (N+1)) (s : Start d D)
  | aux (i : Fin N) (j : Fin (N+1)) (s : Start d D)
  deriving Fintype, DecidableEq

inductive Residual (d D N e : ℕ)
  | next (i : Fin N) (j : Fin (N+1)) (s : Start d D)
  | cross (i : Fin N) (j : Fin (N+1)) (s : Start d D)
  | second (high : Bool) (j : Fin N) (s : Start d D)
  | eqn (high : Bool) (l : Equation d D e)
  | input
  deriving Fintype, DecidableEq

inductive Cost (d D : ℕ)
  | xi
  | off
  | mon (w : Mono d D)
  | quo (w : Mono d D)
  | scaled (w : Mono d D)
  deriving Fintype, DecidableEq

def idx (n i : ℕ) : Fin (n+1) := ⟨min i n, by omega⟩

@[simp] theorem idx_fin {n : ℕ} (i : Fin (n+1)) : idx n i.val = i :=
  Fin.ext (min_eq_left (by omega))

namespace System
variable {d D : ℕ} (P : System d D)

abbrev Col := Column d D P.N
abbrev Err := Residual d D P.N P.e
abbrev Var := (P.Col × Fin 3) ⊕ Fin 4
abbrev Free (R : Type) := P.Var → R

def cell (i j : ℕ) (s : Start d D) : P.Col := .grid (idx _ i) (idx _ j) s

def unit : P.Var := .inl (P.cell 0 0 .one, 0)

structure Pt (P : System d D) (R : Type) where
  X : R
  M : R
  t : R
  f : P.Free R

variable {P} {R : Type}

def table (f : P.Free R) (i j : ℕ) (s : Start d D) := f (.inl (P.cell i j s, 0))

def first (f : P.Free R) : Start d D → R := table f 0 0

def base (f : P.Free R) := table f 1 0 .one

def pad (f : P.Free R) (i : Fin 4) := f (.inr i)

def high (P : System d D) (b : Bool) := if b then P.J else 0

variable [CommRing R]

def guard (z : P.Pt R) (c : P.Col) :=
  let w := z.f (.inl (c, 0))
  let u := z.f (.inl (c, 1))
  let v := z.f (.inl (c, 2))
  z.t*w^2 - 2*z.X*w*u - 2*z.M*w*v + u^2 + v^2

theorem guard_eq (z : P.Pt R) (c : P.Col) :
    guard z c = (z.t - z.X^2 - z.M^2)*z.f (.inl (c, 0))^2 +
      (z.f (.inl (c, 1))-z.X*z.f (.inl (c, 0)))^2 +
      (z.f (.inl (c, 2))-z.M*z.f (.inl (c, 0)))^2 := by
  unfold guard
  ring

def residual (n : R) (f : P.Free R) : P.Err → R
  | .next i j s =>
    f (.inl (.aux i j s, 0)) - f (.inl (P.cell (i.val+1) j.val s, 2))
  | .cross i j s =>
    f (.inl (.aux i j s, 2)) + table f (i.val+1) j.val s - f (.inl (.grid i.castSucc j s, 1))
  | .second highBit j s =>
    table f (P.high highBit) (j.val+1) s - f (.inl (P.cell (P.high highBit) j.val s, 2))
  | .eqn highBit e => (P.expr e).read (table f) (P.high highBit) 0
  | .input => table f P.J 0 (start D [P.input]) - n * table f P.J 0 .one

def cost (M : R) (f : P.Free R) : Cost d D → R
  | .xi => base f
  | .off => 2*(M-table f (2*P.J) 0 .one)
  | .mon w => first f (.mon w)
  | .quo w => first f (.quo w)
  | .scaled w => 16*table f (P.J-1) 0 (.mon w)

def energy (n : R) (z : P.Pt R) :=
  (∑ c, guard z c) + ∑ r, (residual n z.f r)^2

def penalty (M : R) (f : P.Free R) := ∑ i, (cost M f i)^2

def cubic (n : R) (z : P.Pt R) :=
  128^2 * energy n z + penalty z.M z.f + padCost (pad z.f) - z.M

def On [LinearOrder R] (bd : Bool) (z : P.Pt R) : Prop :=
  z.f P.unit = 1 ∧ z.X^2 + z.M^2 ≤ z.t ∧ (bd = true → z.t = z.X^2 + z.M^2)

section Ordered
variable [LinearOrder R] [IsStrictOrderedRing R] {z : P.Pt R}

theorem guard_nn (h : z.X^2 + z.M^2 ≤ z.t) (c : P.Col) : 0 ≤ guard z c := by
  rw [guard_eq]
  have : 0 ≤ z.t-z.X^2-z.M^2 := by linarith
  positivity

theorem energy_nn (n : R) (h : z.X^2 + z.M^2 ≤ z.t) : 0 ≤ energy n z :=
  add_nonneg (Finset.sum_nonneg (fun c _ => guard_nn h c)) (sumSq_nonneg _)

theorem lower (n : R) (h : z.X^2 + z.M^2 ≤ z.t) : -z.M ≤ cubic n z := by
  have := energy_nn n h
  unfold cubic penalty padCost
  linarith only [this, sumSq_nonneg (cost z.M z.f), sumSq_nonneg (pad z.f)]

theorem residual_le (n : R) (h : z.X^2 + z.M^2 ≤ z.t) (e : P.Err) :
    (residual n z.f e)^2 ≤ energy n z :=
  (charge _ (fun i => sq_nonneg (residual n z.f i)) e).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg (fun c _ => guard_nn h c)))

structure Control (z : P.Pt R) (c : P.Col) (E : R) : Prop where
  slack : (z.t - z.X^2 - z.M^2)*z.f (.inl (c, 0))^2 ≤ E
  colX : (z.f (.inl (c, 1))-z.X*z.f (.inl (c, 0)))^2 ≤ E
  colM : (z.f (.inl (c, 2))-z.M*z.f (.inl (c, 0)))^2 ≤ E

theorem controls (n : R) (h : z.X^2 + z.M^2 ≤ z.t) (c : P.Col) :
    Control z c (energy n z) := by
  have a := (charge _ (guard_nn h) c).trans
    (le_add_of_nonneg_right (sumSq_nonneg (residual n z.f)))
  rw [guard_eq] at a
  have b := mul_nonneg (show 0 ≤ z.t-z.X^2-z.M^2 by linarith only [h])
    (sq_nonneg (z.f (.inl (c,0))))
  have d1 := sq_nonneg (z.f (.inl (c,1))-z.X*z.f (.inl (c,0)))
  have d2 := sq_nonneg (z.f (.inl (c,2))-z.M*z.f (.inl (c,0)))
  unfold energy
  constructor <;> linarith only [a, b, d1, d2]

theorem cost_le (M : R) (f : P.Free R) (i : Cost d D) : cost M f i ^ 2 ≤ penalty M f :=
  charge _ (fun j => sq_nonneg (cost M f j)) i

theorem contributions (n : R) (h : z.X^2 + z.M^2 ≤ z.t) :
    128^2*energy n z ≤ cubic n z + z.M ∧ penalty z.M z.f ≤ cubic n z + z.M ∧
    padCost (pad z.f) ≤ cubic n z + z.M := by
  have he := energy_nn n h
  have hc : 0 ≤ penalty z.M z.f := sumSq_nonneg _
  have hp : 0 ≤ padCost (pad z.f) := sumSq_nonneg _
  unfold cubic
  constructor
  · linarith only [hc, hp]
  constructor <;> linarith only [he, hc, hp]

end Ordered
end System
end Squares.Digits
