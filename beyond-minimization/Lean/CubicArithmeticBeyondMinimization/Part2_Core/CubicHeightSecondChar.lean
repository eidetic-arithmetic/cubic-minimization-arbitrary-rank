import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightCubicRing

/-! The characteristic polynomial over the first order has coefficients with small integer representatives. -/

set_option autoImplicit false
namespace CubicMin.Height



namespace Bounded

variable {R : Roots} {M a b c : ℝ}

theorem twice (h : Bounded R M a) : Bounded R (M+M) (2*a) := by
  rw [two_mul]
  exact h.add h

theorem thrice (h : Bounded R M a) : Bounded R ((M+M)+M) (3*a) := by
  rw [show 3*a = 2*a+a by ring]
  exact h.twice.add h

theorem square (h : Bounded R M a) : Bounded R (5*M*M) (a^2) := by
  rw [sq]
  exact h.mul h

theorem cube (h : Bounded R M a) : Bounded R (5*(5*M*M)*M) (a^3) := by
  rw [show a^3 = a^2*a by ring]
  exact h.square.mul h

theorem second_coeffs (h : 1 ≤ M) (ha : Bounded R M a)
    (hb : Bounded R M b) (hc : Bounded R M c) :
    Bounded R (1000*M^3) (3*a+b+c) ∧
    Bounded R (1000*M^3) (3*a^2+2*a*b+2*a*c-3*b*c-2*c^2) ∧
    Bounded R (1000*M^3)
      (a^3+a^2*b+a^2*c-3*a*b*c-2*a*c^2+b^3+b^2*c+c^3) := by
  have h₂ := one_le_pow₀ h (n := 2)
  have h₃ := one_le_pow₀ h (n := 3)
  have h₄ := mul_le_mul_of_nonneg_right h (sq_nonneg M)
  have h₅ := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ M)
  refine ⟨((ha.thrice.add hb).add hc).mono (by linarith), ?_, ?_⟩
  · have q := (((ha.square.thrice.add (ha.twice.mul hb)).add
      (ha.twice.mul hc)).sub (hb.thrice.mul hc)).sub hc.square.twice
    exact q.mono (by linarith)
  · have d := ((((((ha.cube.add (ha.square.mul hb)).add
      (ha.square.mul hc)).sub ((ha.thrice.mul hb).mul hc)).sub
      (ha.twice.mul hc.square)).add hb.cube).add (hb.square.mul hc)).add hc.cube
    exact d.mono (by linarith)

end Bounded

noncomputable def combine (R : Roots) (a b c : ℝ) : ℝ := a+b*R.s+c*R.s^2

set_option maxHeartbeats 500000 in
theorem combine_char (R : Roots) (a b c : ℝ) :
    combine R a b c ^ 3 - (3*a+b+c)*combine R a b c^2 +
      (3*a^2+2*a*b+2*a*c-3*b*c-2*c^2)*combine R a b c =
      a^3+a^2*b+a^2*c-3*a*b*c-2*a*c^2+b^3+b^2*c+c^3 := by
  unfold combine
  linear_combination (b^3+b^2*c+c^3*R.s^3+c^3+R.s^2*(3*b*c^2+c^3)+
    R.s*(3*b^2*c+2*b*c^2)) * R.es

end CubicMin.Height
