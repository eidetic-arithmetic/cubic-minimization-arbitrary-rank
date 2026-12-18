import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightPowers

/-! An explicit initial dimension count and a valid numerical scale through the last square. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real


structure Plan (R : Roots) (H m n : ℕ) : Prop where
  huge : 1000000 ≤ (H:ℝ)
  hm : 0 < m
  number : (m:ℝ)+n ≤ exp H
  tiny : |n*R.a-m*R.b| ≤ exp (-(2*(H:ℝ)^150))

namespace Plan

variable {R : Roots} {H m n : ℕ} (P : Plan R H m n)
include P

theorem hpos : 0 < H := by
  exact_mod_cast (show 0 < (H:ℝ) by linarith [P.huge])

theorem length : (Fintype.card (Cell (H^31) (H^12)):ℝ) ≤ exp ((H:ℝ)^35) := by
  simp only [Cell,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  rw [← pow_add]
  have h := pow_exp (Nat.cast_nonneg (α := ℝ) H)
    (by linarith [add_one_le_exp H] : (H:ℝ) ≤ exp H) 43
  exact h.trans (exp_le_exp.mpr (by norm_num; exact (Budget.coeff P.huge).2.1))

theorem nodes {D : ℕ} (hd : D ≤ H^45) :
    16*(((m:ℝ)+n)*D) ≤ exp (50*(H:ℝ)) := by
  have h₁ : (16:ℝ) ≤ exp H := by linarith [add_one_le_exp H,P.huge]
  have h₂ : (D:ℝ) ≤ exp ((45:ℕ)*(H:ℝ)) :=
    le_trans (by exact_mod_cast hd : (D:ℝ) ≤ (H:ℝ)^45)
      (pow_exp (by positivity) (by linarith [add_one_le_exp H]) _)
  refine (mul_le_mul h₁ (mul_le_mul P.number h₂ (by positivity) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  norm_num
  linarith [P.huge]

theorem dim :
    5*Fintype.card (Cell (H^20) (H^20) × Nine) <
      Fintype.card (Cell (H^31) (H^12)) := by
  simp only [Cell,Nine,Fintype.card_prod,Fintype.card_fin]
  have h' : 45 < H^3 := by
    have hpp : 1000000 ≤ H := by exact_mod_cast P.huge
    have h₁ := pow_le_pow_right₀ (show 1 ≤ H by omega) (show 1 ≤ 3 by decide)
    rw [pow_one] at h₁
    omega
  have h₀ := P.hpos
  calc
    _ = 45*H^40 := by ring
    _ < H^3*H^40 := Nat.mul_lt_mul_of_pos_right h' (by positivity)
    _ = _ := by ring

theorem scale {D : ℕ} (h₁ : H^20 ≤ D) (h₂ : D ≤ H^45) :
    Scale R m n D (H^31) (H^12) (50*H) ((H:ℝ)^35)
      ((H:ℝ)^37+(H:ℝ)^15*D) ((H:ℝ)^150) := by
  have h₀ := P.hpos
  refine ⟨P.hm,lt_of_lt_of_le (by positivity) h₁,by positivity,
    by linarith [P.huge],(Budget.coeff P.huge).1,P.nodes h₂,P.length,?_,?_,?_,P.tiny⟩
  · push_cast
    exact Budget.cap P.huge (by positivity)
  · exact Budget.loss P.huge (by exact_mod_cast h₁)
  · exact Budget.budget P.huge (by positivity) (by exact_mod_cast h₂)

theorem seed :
    ∃ c : Coeff (H^31) (H^12), (∃ i, c i ≠ 0) ∧ (∀ i, |(c i:ℝ)| ≤ exp ((H:ℝ)^35)) ∧
      ∀ p < H^20, ∀ q < H^20, value R m n c p q = 0 := by
  have h := P.hpos
  have hd : H^20 ≤ H^45 := pow_le_pow_right₀ (show 1 ≤ H from h) (by decide)
  apply aux_poly R m n (H^20) (Budget.coeff P.huge).1 P.length P.dim
  intro p hp q hq i j
  have hr : ((m:ℝ)+n)*((H^20:ℕ):ℝ) ≤ exp (50*H) := by
    linarith [P.nodes hd,show 0 ≤ ((m:ℝ)+n)*((H^20:ℕ):ℝ) by positivity]
  refine (entry_size hp.le hq.le (by positivity) hr i j).trans (exp_le_exp.mpr ?_)
  push_cast
  exact (Budget.coeff P.huge).2.2

end Plan

end CubicMin.Height
