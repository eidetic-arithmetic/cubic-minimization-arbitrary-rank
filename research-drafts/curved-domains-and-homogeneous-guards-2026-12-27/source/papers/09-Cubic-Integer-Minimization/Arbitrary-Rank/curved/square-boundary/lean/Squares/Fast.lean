import Squares.Layers

/-!
Cheap trials before general lattice reduction. Guess a polynomial centre
from rounded samples in the falling factorial basis. It may be wrong, so
always verify the strip inequalities. Diagonal certificates also save
work on the homogeneous comparisons with zero rows.
-/

namespace Squares.One.Search.Family
open Curve Filter

def interpolation (f : ℤ → ℤ) : ℕ → Curve × Curve
  | 0 => (k 0,k 1)
  | n+1 =>
    let (p,b) := interpolation f n
    let a := (f n - p n) / b n
    (if a = 0 then p else p + k a*b,b * (var-k n))

variable {I : Type} (Q : Family I)

def guess (i : I) :=
  (interpolation (fun n => -(Q.b i n) / Q.G i i n) ((Q.b i).deg+1)).1

variable [Fintype I] [DecidableEq I]

def Diagonal :=
  (∀ x ≥ 0, 0 ≤ Q.c x) ∧ ∀ i, (∀ x ≥ 0, Q.b i x = 0) ∧ (∀ x ≥ 0, 0 ≤ Q.G i i x) ∧
    ∀ j, j = i ∨ ∀ x ≥ 0, Q.G i j x = 0

def diagTrial : Seek Q.Diagonal :=
  Q.c.ray.both (Seek.all fun i => ((Q.b i).eqRay (k 0)).both ((Q.G i i).ray.both
    (Seek.all fun j => (Seek.check (j=i)).either ((Q.G i j).eqRay (k 0)))))

omit [DecidableEq I] in
theorem Diagonal.good (h : Q.Diagonal) : Q.Good := by
  intro x hx z
  refine add_nonneg (add_nonneg (Finset.sum_nonneg ?_) ?_) (h.1 x hx)
  · intro i _
    apply Finset.sum_nonneg
    intro j _
    rcases (h.2 i).2.2 j with eq|zero
    · subst j
      rw [mul_assoc]
      exact mul_nonneg ((h.2 i).2.1 x hx) (mul_self_nonneg _)
    simp only [row,zero x hx,zero_mul,le_refl]
  apply mul_nonneg (by decide)
  exact Finset.sum_nonneg fun i _ => by simp only [priceAt,(h.2 i).1 x hx,zero_mul,le_refl]

def fast (fallback : Seek Q.Good) : Seek Q.Good where
  trial n := decide (0 ≤ Q.c 0) && (Q.diagTrial.trial n || fallback.trial n)
  safe n a := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).2).elim
    (fun t => (Q.diagTrial.safe n t).good Q) (fallback.safe n)
  live h := by
    have h0 : 0 ≤ Q.c 0 := by simpa [val,value] using h 0 le_rfl 0
    exact (fallback.live h).mono fun _ e => Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true h0,Bool.or_eq_true_iff.mpr (.inr e)⟩

end Squares.One.Search.Family
