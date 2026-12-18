import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardProduct
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-! Weighted spheres. Each squaring step adds only one new coordinate. -/

set_option autoImplicit false
namespace CubicMin.Hard
namespace Sphere


abbrev Slot (i : ℕ) := Option (Fin (i+1))
abbrev Row (i : ℕ) := Slot i → ℤ

def weight : (i : ℕ) → Fin (i+1) → ℤ
  | 0 => fun _ => 3
  | i+1 => Fin.cases 1 fun j => 2 * weight i j

def wt (i : ℕ) : Row i
  | none => 1
  | some j => weight i j

def budget (i : ℕ) : ℤ := 4 * 2^i

theorem wt_ge (i : ℕ) (j : Slot i) : 1 ≤ wt i j := by
  cases j with
  | none => exact le_refl _
  | some j =>
    simp only [wt]
    induction i with
    | zero => simp [weight]
    | succ i ih =>
      cases j using Fin.cases with
      | zero => simp [weight]
      | succ j =>
        simp only [weight, Fin.cases_succ]
        have := ih j
        omega

theorem wt_sum (i : ℕ) : ∑ j, wt i j = budget i := by
  induction i with
  | zero => simp [Fintype.sum_option, wt, weight, budget]
  | succ i ih =>
    rw [Fintype.sum_option] at ih ⊢
    simp only [wt] at ih ⊢
    rw [Fin.sum_univ_succ]
    simp only [weight, Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum]
    unfold budget at ih ⊢
    rw [pow_succ]
    linarith

theorem budget_pos (i : ℕ) : 0 < budget i := by unfold budget; positivity
theorem budget_step (i : ℕ) : budget (i+1) = 2 * budget i := by
  unfold budget
  rw [pow_succ]
  ring

variable {i : ℕ}
def energy (v : Row i) : ℤ := ∑ j, wt i j * v j ^ 2
def tail (v : Row i) : ℤ := ∑ j, weight i j * v (some j)^2

def double (v : Row i) : Row (i+1)
  | none => v none ^ 2
  | some j => Fin.cases (tail v) (fun k => v none * v (some k)) j

theorem energy_split (v : Row i) : energy v = v none ^ 2 + tail v := by
  simp [energy, Fintype.sum_option, wt, tail]

theorem energy_double (v : Row i) : energy (double v) = (energy v)^2 := by
  rw [energy_split, energy_split v]
  have e : tail (double v) = tail v ^ 2 + 2 * v none ^ 2 * tail v := by
    unfold tail
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [weight, Fin.cases_zero, double, Fin.cases_succ, one_mul]
    apply congrArg₂ (· + ·) rfl
    apply Finset.sum_congr rfl
    intros
    ring
  rw [e]
  simp only [double]
  ring

theorem term_nonneg (v : Row i) (j : Slot i) : 0 ≤ wt i j * v j ^ 2 :=
  mul_nonneg (le_trans (by decide) (wt_ge _ _)) (sq_nonneg _)

theorem energy_nonneg (v : Row i) : 0 ≤ energy v :=
  Finset.sum_nonneg fun j _ => term_nonneg v j

theorem energy_entry (v : Row i) (j : Slot i) : v j ^ 2 ≤ energy v := by
  apply le_trans _ (Finset.single_le_sum (fun k _ => term_nonneg v k)
    (Finset.mem_univ j))
  exact le_mul_of_one_le_left (sq_nonneg _) (wt_ge _ _)

def box (t : ℤ) (v : Row i) : Prop := ∀ j, -t ≤ v j ∧ v j ≤ t

theorem energy_box {t : ℤ} {v : Row i} (hv : box t v) :
    energy v ≤ budget i * t^2 := by
  rw [← wt_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (sq_le_sq' (hv j).1 (hv j).2)
    (le_trans (by decide) (wt_ge i j))

theorem box_of_energy {t : ℤ} {v : Row i} (ht : 0 ≤ t) (hv : energy v = t^2) :
    box t v := by
  intro j
  have := energy_entry v j
  constructor <;> nlinarith

theorem energy_scale (v : Row i) (z : ℤ) :
    energy (i := i) (fun k => z*v k) = z^2*energy v := by
  simp only [energy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem double_scale (v : Row i) (z : ℤ) :
    double (i := i) (fun k => z*v k) = (fun k => z^2*double v k) := by
  have e : tail (i := i) (fun k => z*v k) = z^2*tail v := by
    simp only [tail, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  funext k
  cases k with
  | none => simp [double, mul_pow]
  | some k =>
    cases k using Fin.cases with
    | zero => simpa only [double, Fin.cases_zero] using e
    | succ j => simp only [double, Fin.cases_succ]; ring

end Sphere

end CubicMin.Hard
