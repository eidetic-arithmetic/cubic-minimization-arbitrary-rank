import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightSecondChar

/-! A nonzero value in the nine-coordinate ring has an elementary exponential lower bound. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real


private theorem low_term {N p q d t : ℝ} (hn : 1 ≤ N)
    (hp : |p| ≤ 5*N) (hq : |q| ≤ 5*N) (ht : |t| ≤ 1) (ht' : t ≠ 0)
    (eq : t^3-p*t^2+q*t = d) :
    ∃ v, (v=p ∨ v=q ∨ v=d) ∧ v ≠ 0 ∧ |v| ≤ 16*N*|t| := by
  have h0 := abs_nonneg t
  have h1 : |p*t| ≤ 5*N := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans hp
  have h2 : |t^2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ h0 ht
  by_cases hd : d = 0
  · have e : t^2-p*t+q = 0 := by
      apply mul_left_cancel₀ ht'
      linarith
    by_cases hq' : q = 0
    · have e' : p = t := by apply mul_left_cancel₀ ht'; linarith
      refine ⟨p,Or.inl rfl,by rwa [e'],?_⟩
      rw [e']
      exact le_mul_of_one_le_left h0 (by linarith)
    · refine ⟨q,Or.inr (Or.inl rfl),hq',?_⟩
      have he : q = (p-t)*t := by linarith
      rw [he,abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) h0
  · refine ⟨d,Or.inr (Or.inr rfl),hd,?_⟩
    have he : d = (t^2-p*t+q)*t := by linarith
    rw [he,abs_mul]
    apply mul_le_mul_of_nonneg_right _ h0
    have hs := abs_sub (t^2) (p*t)
    exact (abs_add_le _ _).trans (by linarith)

theorem cubic_gap {R : Roots} {N p q d t : ℝ} (hn : 1 ≤ N)
    (hp : Bounded R N p) (hq : Bounded R N q) (hd : Bounded R N d) (ht : t ≠ 0)
    (eq : t^3-p*t^2+q*t = d) :
    1 ≤ 1024*N^3*|t| := by
  rcases le_total 1 |t| with h|h
  · have hn' := one_le_pow₀ hn (n := 3)
    exact one_le_mul_of_one_le_of_one_le (by linarith) h
  obtain ⟨v,hv,hne,hsmall⟩ := low_term hn hp.upper hq.upper h ht eq
  have hrep : Bounded R N v := by rcases hv with rfl | rfl | rfl <;> assumption
  have h₁ := hrep.separated hne
  linarith [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 64*N^2 by positivity)]

theorem liouville {R : Roots} {U a b c : ℝ} (hu : 1 ≤ U)
    (ha : Bounded R (exp U) a) (hb : Bounded R (exp U) b) (hc : Bounded R (exp U) c)
    (ht : combine R a b c ≠ 0) : exp (-(100*U)) ≤ |combine R a b c| := by
  have hM := one_le_exp_iff.mpr (by linarith : 0 ≤ U)
  obtain ⟨hp,hq,hd⟩ := Bounded.second_coeffs hM ha hb hc
  have h := cubic_gap (by linarith [one_le_pow₀ hM (n := 3)]) hp hq hd ht (combine_char R a b c)
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  rw [mul_comm]
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h₂ : 2 ≤ exp U := by linarith [add_one_le_exp U]
  have h₃ := pow_le_pow_left₀ (by norm_num) h₂ 91
  rw [show 100*U = 91*U+9*U by ring,exp_add]
  have ep (n : ℕ) : exp (↑n*U) = exp U ^ n := exp_nat_mul U n
  rw [show exp (91*U) = exp U ^ 91 by simpa using ep 91,
      show exp (9*U) = exp U ^ 9 by simpa using ep 9]
  have h₄ : 1024*1000^3 ≤ exp U ^ 91 := le_trans (by norm_num) h₃
  linarith [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ exp U ^ 9 by positivity)]

end CubicMin.Height
