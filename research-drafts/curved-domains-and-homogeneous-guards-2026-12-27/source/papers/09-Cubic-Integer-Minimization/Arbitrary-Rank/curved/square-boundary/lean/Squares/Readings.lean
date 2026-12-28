import Squares.Residues
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

/-!
The earlier rectangular table. Every shifted report is a linear reading
of a finite part of the grid. Its intended value may have large degree.
Neither of the two formal multipliers is multiplied into a table entry
when the cubic itself is evaluated.
-/
noncomputable section
namespace Squares.Digits

/-- Linear report syntax. The formal shift adds two nonnegative indices. -/
inductive Read (S : Type)
  | zero
  | start (s : S)
  | add (p q : Read S)
  | sub (p q : Read S)
  | scale (c : ℤ) (p : Read S)
  | shift (i j : ℕ) (p : Read S)

namespace Read
variable {S R : Type}

def depth : Read S → ℕ
  | zero | start _ => 0
  | add p q | sub p q => max p.depth q.depth
  | scale _ p => p.depth
  | shift i j p => i+j+p.depth

def sum : {m : ℕ} → (Fin m → Read S) → Read S
  | 0, _ => zero
  | _+1, f => add (f 0) (sum (fun j => f j.succ))

variable [CommRing R]

def exactVal (ξ M : R) (a : S → R) : Read S → R
  | zero => 0
  | start s => a s
  | add p q => exactVal ξ M a p + exactVal ξ M a q
  | sub p q => exactVal ξ M a p - exactVal ξ M a q
  | scale c p => c * exactVal ξ M a p
  | shift i j p => ξ^i * M^j * exactVal ξ M a p

@[simp] theorem exact_sum (ξ M : R) (a : S → R) {m : ℕ} (f : Fin m → Read S) :
    exactVal ξ M a (sum f) = ∑ j, exactVal ξ M a (f j) := by
  induction m with
  | zero => simp [sum, exactVal]
  | succ m ih => rw [sum, exactVal, Fin.sum_univ_succ, ih]

def read (W : ℕ → ℕ → S → R) : Read S → ℕ → ℕ → R
  | zero, _, _ => 0
  | start s, i, j => W i j s
  | add p q, i, j => read W p i j + read W q i j
  | sub p q, i, j => read W p i j - read W q i j
  | scale c p, i, j => c * read W p i j
  | shift u v p, i, j => read W p (i+u) (j+v)

theorem read_exact {W : ℕ → ℕ → S → R} {N : ℕ} {ξ M : R} {a : S → R}
    (good : ∀ i ≤ N, ∀ j ≤ N, ∀ s, W i j s = ξ^i * M^j * a s)
    (p : Read S) (i j : ℕ) (h : i+j+p.depth ≤ N) :
    p.read W i j = ξ^i * M^j * p.exactVal ξ M a := by
  induction p generalizing i j with
  | zero => simp [read, exactVal]
  | start s => exact good i (by omega) j (by omega) s
  | add p q hp hq =>
    rw [depth] at h
    rw [read, exactVal, hp i j (by omega), hq i j (by omega), mul_add]
  | sub p q hp hq =>
    rw [depth] at h
    rw [read, exactVal, hp i j (by omega), hq i j (by omega), mul_sub]
  | scale c p hp =>
    rw [depth] at h
    rw [read, exactVal, hp i j h]
    ring
  | shift u v p hp =>
    rw [depth] at h
    rw [read, exactVal, hp (i+u) (j+v) (by omega), pow_add, pow_add]
    ring
end Read

variable {d D : ℕ}

/-- The denominator-free monomial and quotient table, excluding the literal one. -/
abbrev Mono (d D : ℕ) := {w : Word d // w ≠ [] ∧ w.length ≤ D}

def pack (w : Mono d D) : Σ k : Fin (D+1), Fin k.val → Fin d :=
  ⟨⟨w.val.length, by have := w.property.2; omega⟩, w.val.get⟩

instance : Fintype (Mono d D) := by
  apply Fintype.ofInjective pack
  intro a b he
  have t := congrArg (fun p : Σ k : Fin (D+1), Fin k.val → Fin d => List.ofFn p.2) he
  exact Subtype.ext (by simpa [pack] using t)

inductive Start (d D : ℕ)
  | one
  | mon (w : Mono d D)
  | quo (w : Mono d D)
  deriving DecidableEq, Fintype

def start (D : ℕ) (w : Word d) : Start d D :=
  if h : w ≠ [] ∧ w.length ≤ D then .mon ⟨w,h⟩ else .one

@[simp] theorem start_nil : start D ([] : Word d) = .one := by simp [start]

@[simp] theorem start_mon (w : Mono d D) : start D w.val = .mon w := by
  simp [start, w.property.1, w.property.2]

def topIndex (w : Mono d D) : Fin d :=
  w.val.toFinset.max' (by
    have := w.property.1
    cases he : w.val with
    | nil => contradiction
    | cons i l => exact ⟨i, by simp⟩)

theorem mem_top (w : Mono d D) : topIndex w ∈ w.val :=
  List.mem_toFinset.mp (Finset.max'_mem _ _)

theorem le_top (w : Mono d D) {i : Fin d} (hi : i ∈ w.val) : i ≤ topIndex w :=
  Finset.le_max' _ _ (List.mem_toFinset.mpr hi)

theorem top_below (w : Mono d D) : Below ((topIndex w).val+1) w.val := by
  intro i hi
  exact Nat.lt_succ_of_le (le_top w hi)

/-- A nonempty input alphabet and a finite list of integer polynomials.
A single polynomial is obtained by taking e = 1. -/
structure System (d D : ℕ) where
  input : Fin d
  pos : 1 ≤ D
  e : ℕ
  m : ℕ
  term : Fin m → Word d
  degree : ∀ i, (term i).length ≤ D
  coeff : Fin e → Fin m → ℤ

namespace System

def lin {R : Type} [CommRing R] (P : System d D) (u : Word d → R) (j : Fin P.e) :=
  ∑ i, (P.coeff j i : R) * u (P.term i)

def Solves (P : System d D) (n : ℤ) (a : Fin d → ℤ) : Prop :=
  a P.input = n ∧ ∀ j, P.lin (prod a) j = 0

def Accepts (P : System d D) (n : ℤ) : Prop := ∃ a, P.Solves n a

def J (_P : System d D) := 2*d*D+2

theorem jpos (P : System d D) : 2 ≤ P.J := by unfold J; omega

end System
end Squares.Digits
