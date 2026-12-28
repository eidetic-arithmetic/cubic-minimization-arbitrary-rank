import Squares.Ideal

/-! Exact unpadded score on the true polynomial tables, including at the origin. -/
noncomputable section
namespace Squares.Digits.System
variable {d D : ℕ} (P : System d D) {R : Type} [CommRing R]

def trueCost (ξ : R) (v : Fin d → R) : Cost d D → R
  | .xi => ξ
  | .off => 2*(code P.J ξ v-ξ^(2*P.J))
  | .mon w => prod v w.val
  | .quo w => trueQ ξ v (topIndex w) w.val
  | .scaled w => 16*(ξ^(P.J-1)*prod v w.val)

def score (ξ : R) (v : Fin d → R) :=
  (∑ i, P.trueCost ξ v i ^ 2) - code P.J ξ v

theorem build_base (ξ : R) (v : Fin d → R) (r : Fin 4 → R) :
    base (P.build ξ v r).f = ξ := by
  have := P.wide
  change table (P.clean ξ _ _ r) 1 0 .one = ξ
  rw [P.clean_grid _ _ _ _ _ (by omega) _ (by omega)]
  simp [trueStart]

theorem build_cost (ξ : R) (v : Fin d → R) (r : Fin 4 → R) (i : Cost d D) :
    cost (P.build ξ v r).M (P.build ξ v r).f i = P.trueCost ξ v i := by
  have := P.wide
  cases i with
  | xi => exact P.build_base ξ v r
  | off =>
    rw [cost, trueCost]
    unfold build point
    rw [P.clean_grid _ _ _ _ _ (by omega) _ (by omega)]
    simp [trueStart]
  | mon w => exact P.clean_first _ _ _ _ _
  | quo w => exact P.clean_first _ _ _ _ _
  | scaled w =>
    rw [cost, trueCost]
    unfold build point
    rw [P.clean_grid _ _ _ _ _ (by omega) _ (by omega)]
    simp [trueStart]

theorem build_value (b : ℤ) (v : Fin d → ℤ) (r : Fin 4 → ℤ) (n : ℤ)
    (valid : b = 0 ∨ P.Solves n v) :
    cubic n (P.build b v r) = P.score b v + padCost r := by
  rw [cubic, P.build_energy v b n r valid, mul_zero, zero_add, penalty, score]
  simp_rw [P.build_cost]
  have hp : pad (P.build b v r).f = r := rfl
  rw [hp, sub_add_eq_add_sub]
  rfl

theorem prod_zero (w : Mono d D) : prod (0 : Fin d → R) w.val = 0 := by
  have := w.property.1
  cases e : w.val with
  | nil => contradiction
  | cons i l => simp [prod]

theorem empty_quotient (k : ℕ) : quotient (0 : R) 0 0 k = 0 := by
  cases k <;> simp [quotient]

theorem score_zero : P.score (0 : R) 0 = 0 := by
  have jp : 2*P.J ≠ 0 := by have := P.jpos; omega
  have hc : code P.J (0 : R) (0 : Fin d → R) = 0 := by
    simp [code, zero_pow jp]
  rw [score, hc, sub_zero]
  apply Finset.sum_eq_zero
  intro i _
  suffices P.trueCost (0 : R) 0 i = 0 by simp [this]
  cases i with
  | xi => rfl
  | off => simp [trueCost, hc, zero_pow jp]
  | mon w => exact prod_zero w
  | quo w =>
    simp [trueCost, trueQ, later, empty_quotient]
  | scaled w => rw [trueCost, prod_zero, mul_zero, mul_zero]

theorem at_origin (n : ℤ) (r : Fin 4 → ℤ) : cubic n (P.build 0 0 r) = padCost r := by
  rw [P.build_value _ _ _ n (.inl rfl), P.score_zero, zero_add]

end Squares.Digits.System
