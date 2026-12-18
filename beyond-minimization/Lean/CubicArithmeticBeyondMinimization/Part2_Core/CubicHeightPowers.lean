import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightScale

/-! Power budgets for all grid sizes, with integral choices of all degree and precision parameters. -/

set_option autoImplicit false
namespace CubicMin.Height



namespace Budget

variable {h d : ℝ}

theorem large_pow (hh : 1000000 ≤ h) (a b : ℕ) (hab : a < b) :
    1000000*h^a ≤ h^b := by
  have h1 : 1 ≤ h := by linarith
  have h0 : 0 ≤ h := by linarith
  have hl := pow_le_pow_right₀ h1 (show a+1 ≤ b from hab)
  rw [pow_succ] at hl
  linarith [mul_le_mul_of_nonneg_left hh (pow_nonneg h0 a)]

theorem coeff (hh : 1000000 ≤ h) : 1 ≤ h^35 ∧ 43*h ≤ h^35 ∧
    h^31*(50*h)+2*h^20*h^12 ≤ h^35 := by
  have h1 : 1 ≤ h := by linarith
  refine ⟨one_le_pow₀ h1,?_,?_⟩
  · linarith [large_pow hh 1 35 (by decide)]
  · linarith [large_pow hh 32 35 (by decide),one_le_pow₀ h1 (n := 32)]

theorem cap (hh : 1000000 ≤ h) (hd : 0 ≤ d) :
    2*h^35+h^31*(50*h)+64*d*h^12+10 ≤ h^37+h^15*d := by
  have h1 : 1 ≤ h := by linarith
  have h₁ := large_pow hh 12 15 (by decide)
  linarith [large_pow hh 35 37 (by decide),large_pow hh 32 35 (by decide),
    one_le_pow₀ h1 (n := 32),mul_le_mul_of_nonneg_right h₁ hd,
    mul_nonneg (pow_nonneg (by linarith : 0 ≤ h) 12) hd]

theorem loss (hh : 1000000 ≤ h) (hd : h^20 ≤ d) :
    1000*(h^37+h^15*d) ≤ d^2 := by
  have h1 : 1 ≤ h := by linarith
  have h0 : 0 ≤ h := by linarith
  have hd' : 0 ≤ d := (pow_nonneg h0 20).trans hd
  have h₂ : h^40 ≤ d^2 := by
    rw [show h^40 = (h^20)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) hd 2
  have h₃ := mul_le_mul_of_nonneg_right ((large_pow hh 15 20 (by decide)).trans hd) hd'
  linarith [large_pow hh 37 40 (by decide),one_le_pow₀ h1 (n := 37),
    mul_nonneg (pow_nonneg h0 15) hd']

theorem budget (hh : 1000000 ≤ h) (hd : 0 ≤ d) (he : d ≤ h^45) :
    d^2*(50*h)+1000*(h^37+h^15*d) ≤ h^150 := by
  have h0 : 0 ≤ h := by linarith
  have h1 : 1 ≤ h := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd he 2) h0
  have h₂ := mul_le_mul_of_nonneg_left he (pow_nonneg h0 15)
  linarith [large_pow hh 91 150 (by decide),
    pow_le_pow_right₀ h1 (show 37 ≤ 91 by decide),
    pow_le_pow_right₀ h1 (show 60 ≤ 91 by decide),one_le_pow₀ h1 (n := 91)]

theorem dominates (hh : 1000000 ≤ h) :
    2*h^35+h^31*(50*h) < h^40/10 := by
  have h1 : 1 ≤ h := by linarith
  linarith [large_pow hh 35 40 (by decide),large_pow hh 32 35 (by decide),
    one_le_pow₀ h1 (n := 32)]

end Budget

end CubicMin.Height
