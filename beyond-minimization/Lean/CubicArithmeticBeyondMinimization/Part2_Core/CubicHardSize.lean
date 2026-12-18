import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardSteps

/-! Polynomial row counts and coefficient bit lengths for symbolic sphere costs. -/

set_option autoImplicit false
namespace CubicMin.Hard



namespace Sphere

variable {ι : Type} {i : ℕ}

theorem boxes_length (t : ι) (v : Slot i → ι) :
    (boxes t v).length = (i+2)*2 := by
  simp [boxes, every_length, ge, Slot]

def count (j : ℕ) := 5 + (j+1)*((j+2)*2)

theorem fitRows_length (t : ι) (v : Names ι) (j : ℕ) :
    (fitRows t v j).length ≤ count j := by
  simp only [fitRows, List.length_append, every_length, boxes_length]
  have h : ∑ k : Fin (j+1), (k.val+2)*2 ≤ (j+1)*((j+2)*2) := by
    calc
      _ ≤ ∑ _ : Fin (j+1), (j+2)*2 := Finset.sum_le_sum fun k _ => by omega
      _ = _ := by simp
  simp [ge, eqn, Slot, count, h]

theorem small_fitRows (t : ι) (v : Names ι) (j : ℕ) {B : ℤ} (hb : 3 ≤ B) :
    small (fitRows t v j) B := by
  simp [fitRows, boxes, lin]
  omega

@[simp] theorem mass_timesEnergy (t : ι) (v : Slot i → ι) :
    (timesEnergy t v).mass = budget i := by
  simp only [timesEnergy, Text.mass_total, Text.mass_times, mon, Text.mass_var, mul_one]
  rw [← wt_sum]
  exact Finset.sum_congr rfl fun k _ => abs_of_pos (wt_ge i k)

theorem weight_sum (i : ℕ) : (∑ k, weight i k) = budget i - 1 := by
  rw [← wt_sum, Fintype.sum_option]
  simp [wt]

theorem mass_mixed (v : Slot i → ι) (w : Slot (i+1) → ι) :
    (mixed v w).mass = 3*budget i - 2 := by
  have hw (k : Fin (i+1)) : 0 < weight i k := wt_ge i (some k)
  have ht (k : Fin (i+1)) : 0 < 2*weight i k := by specialize hw k; positivity
  simp only [mixed, Text.mass_add, Text.mass_total, Text.mass_times, mon, Text.mass_var,
    mul_one, fun k => abs_of_pos (hw k), fun k => abs_of_pos (ht k),
    ← Finset.mul_sum, weight_sum]
  ring

theorem mass_stepCost (t : ι) (v : Slot i → ι) (w : Slot (i+1) → ι) :
    (stepCost t v w).mass = 10 * budget i - 3 := by
  simp only [stepCost, Text.mass_add, Text.mass_sub, Text.mass_times,
    mass_mixed, mass_timesEnergy, mon, Text.mass_var, budget_step]
  norm_num
  ring

def limit (i : ℕ) : ℤ := 2 ^ (10*(i+1)^2)

theorem limit_one (i : ℕ) : 1 ≤ limit i :=
  one_le_pow₀ (by decide : (1:ℤ) ≤ 2)

theorem limit_mono : Monotone limit := by
  intro i j hij
  unfold limit
  exact pow_le_pow_right₀ (by decide) (by gcongr)

theorem prior_le (i : ℕ) : prior i ≤ 16 * (budget i+1)^2 := by
  cases i with
  | zero => decide
  | succ i =>
    rw [prior, factor, budget_step]
    have := budget_pos i
    nlinarith

theorem limit_step (i : ℕ) : (prior i + 10*budget i) * limit i ≤ limit (i+1) := by
  have h := budget_pos i
  have h₁ : prior i + 10*budget i ≤ 64 * budget i ^ 2 := by
    have h₂ : 4 ≤ budget i := by
      unfold budget
      have := one_le_pow₀ (n := i) (by decide : (1:ℤ) ≤ 2)
      omega
    nlinarith [prior_le i]
  have h₂ : 64 * budget i ^ 2 = 2^(10 + i*2) := by
    rw [budget, mul_pow, ← pow_mul, pow_add]
    ring
  refine (mul_le_mul_of_nonneg_right h₁ (by have := limit_one i; omega)).trans ?_
  rw [h₂, limit, ← pow_add, limit]
  exact pow_le_pow_right₀ (by decide) (by nlinarith)

theorem mass_allCost (t : ι) (v : Names ι) (j : ℕ) :
    (allCost t v j).mass ≤ limit j := by
  induction j with
  | zero => exact le_trans (by decide : (0:ℤ) ≤ 1) (limit_one _)
  | succ j ih =>
    rw [allCost, Text.mass_add, Text.mass_times, mass_stepCost, abs_of_pos (prior_pos j)]
    have hu := mul_le_mul_of_nonneg_left ih (prior_pos j).le
    have ht := mul_le_mul_of_nonneg_left (limit_one j) (budget_pos j).le
    nlinarith [limit_step j]

end Sphere

end CubicMin.Hard
