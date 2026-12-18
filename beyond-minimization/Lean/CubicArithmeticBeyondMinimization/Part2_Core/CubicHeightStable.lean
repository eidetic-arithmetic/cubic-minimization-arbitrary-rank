import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightSecond
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! An invariant quadratic form bounds the trace error without estimates on complex powers. -/

set_option autoImplicit false
namespace CubicMin.Height



private theorem bounded_pair {a b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) (hpos : 0 < 4*b-a^2)
    (E : ℕ → ℝ) (h0 : E 0 = 2) (h1 : E 1 = -a)
    (h : ∀ i, E (i+2)+a*E (i+1)+b*E i = 0) (i : ℕ) : |E i| ≤ 2 := by
  let Q (x y : ℝ) := y^2 + a*x*y + b*x^2
  have hstep (x y : ℝ) : Q y (-a*y-b*x) = b*Q x y := by unfold Q; ring
  have hi : Q (E i) (E (i+1)) ≤ 4*b-a^2 := by
    induction i with
    | zero =>
      change Q (E 0) (E 1) ≤ _
      rw [h0,h1]
      unfold Q
      exact le_of_eq (by ring)
    | succ i ih =>
      have he : E (i+2) = -a*E (i+1)-b*E i := by linarith [h i]
      change Q (E (i+1)) (E (i+2)) ≤ _
      rw [he,hstep]
      exact (mul_le_mul_of_nonneg_left ih hb).trans (mul_le_of_le_one_left hpos.le hu)
  apply abs_le_of_sq_le_sq _ (by norm_num)
  apply le_of_mul_le_mul_left _ hpos
  unfold Q at hi
  linarith [sq_nonneg (2*E (i+1)+a*E i)]

theorem stable {r a b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) (hp : 0 < 4*b-a^2)
    (T : ℕ → ℝ) (h0 : T 0 = 3) (h1 : T 1 = r-a)
    (h2 : T 2 - r^2 - a^2 + 2*b = 0)
    (h : ∀ i, T (i+3) = (r-a)*T (i+2)+(r*a-b)*T (i+1)+(r*b)*T i)
    (i : ℕ) : |T i - r^i| ≤ 2 := by
  let E (n : ℕ) := T n - r^n
  have he0 : E 0 = 2 := by simp [E,h0]; norm_num
  have he1 : E 1 = -a := by simp [E,h1]
  have he (k : ℕ) : E (k+3)+a*E (k+2)+b*E (k+1) =
      r*(E (k+2)+a*E (k+1)+b*E k) := by
    simp only [E,h,pow_add]
    ring
  refine bounded_pair hb hu hp E he0 he1 ?_ i
  intro n
  induction n with
  | zero =>
    change E 2 + a*E 1+b*E 0 = 0
    rw [he0,he1]
    change T 2 - r^2 + a*(-a)+b*2 = 0
    linarith
  | succ n ih =>
    change E (n+3)+a*E (n+2)+b*E (n+1) = 0
    rw [he,ih,mul_zero]

end CubicMin.Height
