import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Adjacent
noncomputable section
set_option maxHeartbeats 2000000

def block (t u v w y : ℝ) :=
  u^3-6*t^2*u + (v^3-9*t^2*v) + (w^3-18*t^2*w)
  +6*y*(u*v-t*w)+(9*u+4*v+w)*y^2/2+10^9*y^3

def energy (a b p q r : ℝ) := a*p^2+b*q^2+a*b*r^2

theorem expand_block (a b t p q r y : ℝ) (ha : a^2=2) (hb : b^2=3) :
    block t (a*t+p) (b*t+q) (a*b*t+r) y + 2*(2*a+3*b+6*a*b)*t^3 =
    3*t*energy a b (p+3*(a*b/6)*y) (q+2*(a*b/6)*y) (r-(a*b/6)*y) +
    10^9*y^3 + (p^3+q^3+r^3+6*y*p*q+(9*p+4*q+r)*y^2/2) := by
  unfold block energy
  have aa : a^3=2*a := by rw [pow_succ, ha]
  have bb : b^3=3*b := by rw [pow_succ, hb]
  ring_nf
  simp only [aa,bb,ha,hb]
  ring

/-- Exact change along the integral direction (3,2,-1). -/
theorem parallel_energy (a b p q r u : ℝ) (ha : a^2=2) (hb : b^2=3) :
    energy a b (p+3*u) (q+2*u) (r-u) =
    energy a b p q r + (9*a+4*b+a*b)*u^2 +
       a*b*(b*p+a*q-r)*2*u := by
  unfold energy
  ring_nf
  simp only [ha,hb]
  ring

theorem off_line (a b p q r u : ℝ) (i j l : ℤ)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : |p| ≤ 1/1000) (hq : |q| ≤ 1/1000) (hr : |r| ≤ 1/1000)
    (h : i+3*l ≠ 0 ∨ j+2*l ≠ 0) :
    1/100 ≤ energy a b (p+i+3*u) (q+j+2*u) (r+l-u) := by
  let x := p+(i:ℝ)+3*u
  let y := q+(j:ℝ)+2*u
  let z := r+(l:ℝ)-u
  have hab : 1 ≤ a*b := by nlinarith
  have key : 1/100 ≤ x^2+y^2+z^2 := by
    by_contra! hl
    have hx : -1/10 < x ∧ x < 1/10 := by
      constructor <;> nlinarith [sq_nonneg y, sq_nonneg z]
    have hy : -1/10 < y ∧ y < 1/10 := by
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg z]
    have hz : -1/10 < z ∧ z < 1/10 := by
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    dsimp only [x,y,z] at hx hy hz
    have hi : (-1:ℝ) < ↑(i+3*l) ∧ (↑(i+3*l) : ℝ) < 1 := by
      push_cast; constructor <;> linarith [abs_le.mp hp, abs_le.mp hr]
    have hj : (-1:ℝ) < ↑(j+2*l) ∧ (↑(j+2*l) : ℝ) < 1 := by
      push_cast; constructor <;> linarith [abs_le.mp hq, abs_le.mp hr]
    norm_cast at hi hj
    omega
  change _ ≤ a*x^2+b*y^2+a*b*z^2
  nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg x),
    mul_le_mul_of_nonneg_right hb (sq_nonneg y),
    mul_le_mul_of_nonneg_right hab (sq_nonneg z)]

theorem line_loss (a b p q r u δ : ℝ) (ha : a^2=2) (hb : b^2=3)
    (pa : 1 ≤ a) (pb : 1 ≤ b) (small : |b*p+a*q-r| ≤ δ) :
    energy a b p q r + u^2 - δ^2 ≤ energy a b (p+3*u) (q+2*u) (r-u) := by
  rw [parallel_energy a b p q r u ha hb]
  have h : (b*p+a*q-r)^2 ≤ δ^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) small 2
  have c : (a*b)^2 = 6 := by rw [mul_pow,ha,hb]; norm_num
  have h' : (a*b*u)^2 = 6*u^2 := by rw [mul_pow,c]
  have d : 7 ≤ 9*a+4*b+a*b := by nlinarith
  nlinarith only [h,h',sq_nonneg (a*b*u+(b*p+a*q-r)),
    mul_le_mul_of_nonneg_right d (sq_nonneg u)]

end
end Adjacent
