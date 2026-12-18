import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardScale
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardPanel

/-! Symbolic rows and cubic costs for one whole sequence of sphere identities. -/

set_option autoImplicit false
namespace CubicMin.Hard



namespace Sphere

variable {ι : Type} {i : ℕ}

abbrev Names (ι : Type) := (i : ℕ) → Slot i → ι

def readTable (x : ι → ℤ) (v : Names ι) : Table := fun i k => x (v i k)

noncomputable def boxes (t : ι) (v : Slot i → ι) : Rows ι :=
  every fun k => ge (lin t + lin (v k)) ++ ge (lin t - lin (v k))

noncomputable def fitRows (t : ι) (v : Names ι) (j : ℕ) : Rows ι :=
  ge (lin t) ++ every (fun k => eqn (.times 2 (lin (v 0 k))) (lin t)) ++
    every (fun k : Fin (j+1) => boxes t (v k.val))

@[simp] theorem holds_boxes (x : ι → ℤ) (t : ι) (v : Slot i → ι) :
    holds x (boxes t v) ↔ box (x t) (fun k => x (v k)) := by
  simp only [boxes, holds_every, holds_append, holds_ge, Text.read_add, Text.read_sub,
    read_lin, box]
  apply forall_congr'
  intro k
  omega

@[simp] theorem holds_fitRows (x : ι → ℤ) (t : ι) (v : Names ι) (j : ℕ) :
    holds x (fitRows t v j) ↔ 0 ≤ x t ∧ fits (x t) (readTable x v) j := by
  simp only [fitRows, holds_append, holds_every, holds_ge, holds_eqn, read_lin,
    Text.read_times, holds_boxes, fits, readTable, and_assoc]
  exact and_congr_right' (and_congr_right'
    ⟨fun h k hk => h ⟨k, Nat.lt_succ_of_le hk⟩, fun h k => h k.val (Nat.le_of_lt_succ k.isLt)⟩)

noncomputable def timesEnergy (t : ι) (v : Slot i → ι) : Cube ι :=
  Text.total fun k => Text.times (wt i k) (mon t (v k) (v k))

noncomputable def mixed (v : Slot i → ι) (w : Slot (i+1) → ι) : Cube ι :=
  mon (w none) (v none) (v none) +
    (Text.total (fun k => Text.times (weight i k)
      (mon (w (some 0)) (v (some k)) (v (some k)))) +
     Text.total (fun k => Text.times (2*weight i k)
      (mon (w (some k.succ)) (v none) (v (some k)))))

noncomputable def stepCost (t : ι) (v : Slot i → ι) (w : Slot (i+1) → ι) : Cube ι :=
  timesEnergy t w - Text.times 2 (mixed v w) + Text.times 2 (timesEnergy t v) - mon t t t

noncomputable def allCost (t : ι) (v : Names ι) : ℕ → Cube ι
  | 0 => 0
  | k+1 => Text.times (prior k) (allCost t v k) + stepCost t (v k) (v (k+1))

@[simp] theorem read_timesEnergy (x : ι → ℤ) (t : ι) (v : Slot i → ι) :
    (timesEnergy t v).read (atCube x) = x t * energy (i := i) (fun k => x (v k)) := by
  simp only [timesEnergy, Text.read_total, Text.read_times, read_mon, energy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

@[simp] theorem read_mixed (x : ι → ℤ) (v : Slot i → ι) (w : Slot (i+1) → ι) :
    (mixed v w).read (atCube x) =
      inner (i := i+1) (fun k => x (w k)) (double (fun k => x (v k))) := by
  simp only [mixed, Text.read_add, read_mon, Text.read_total, Text.read_times, inner,
    Fintype.sum_option, wt, double, one_mul]
  rw [Fin.sum_univ_succ (n := i+1)]
  simp only [weight, Fin.cases_zero, Fin.cases_succ, tail, one_mul, Finset.mul_sum]
  congr 1
  · ring
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem read_stepCost (x : ι → ℤ) (t : ι) (v : Slot i → ι) (w : Slot (i+1) → ι) :
    (stepCost t v w).read (atCube x) =
      price (i := i) (x t) (fun k => x (v k)) (fun k => x (w k)) := by
  simp only [stepCost, Text.read_add, Text.read_sub, Text.read_times,
    read_timesEnergy, read_mixed, read_mon, price]
  ring

@[simp] theorem read_allCost (x : ι → ℤ) (t : ι) (v : Names ι) (j : ℕ) :
    (allCost t v j).read (atCube x) = cost (x t) (readTable x v) j := by
  induction j with
  | zero => simp [allCost, cost]
  | succ j ih =>
    rw [allCost, Text.read_add, Text.read_times, ih, read_stepCost, cost]
    rfl

end Sphere

end CubicMin.Hard
