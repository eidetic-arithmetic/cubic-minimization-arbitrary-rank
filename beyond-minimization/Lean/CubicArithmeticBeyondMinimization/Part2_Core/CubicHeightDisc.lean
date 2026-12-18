import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightAnisotropic

/-! Explicit characteristic polynomials and their discriminants for the two chosen cubic orders. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard


def quadA (x : Trip) : ℤ := 3*x.a^2+4*x.a*x.c-x.b^2-3*x.b*x.c+x.c^2
def quadB (x : Trip) : ℤ := 3*x.a^2+2*x.a*x.b+2*x.a*x.c-3*x.b*x.c-2*x.c^2

def disc (p q r : ℤ) : ℤ := p^2*q^2-4*q^3-4*p^3*r-27*r^2+18*p*q*r

set_option maxHeartbeats 800000 in
theorem disc_a (x : Trip) : disc (traceA x) (quadA x) x.norm =
    -23 * (x.b^3-x.b*x.c^2-x.c^3)^2 := by
  unfold disc traceA quadA Trip.norm
  ring

set_option maxHeartbeats 800000 in
theorem disc_b (x : Trip) : disc (traceB x) (quadB x) (Second.norm x) =
    -31 * (x.b^3+2*x.b^2*x.c+x.b*x.c^2-x.c^3)^2 := by
  unfold disc traceB quadB Second.norm
  ring

noncomputable def atRoot (x : Trip) (r : ℝ) : ℝ := x.a + x.b*r + x.c*r^2

theorem at_a (R : Roots) (n : ℕ) : atRoot (Trip.power n) R.r = R.r^n := by
  induction n with
  | zero => simp [atRoot,Trip.one,Trip.power]
  | succ n ih =>
    rw [Trip.power,pow_succ,← ih]
    simp only [atRoot,Trip.step]
    push_cast
    linear_combination -((Trip.power n).c:ℝ) * R.er

theorem at_b (R : Roots) (n : ℕ) : atRoot (Second.power n) R.s = R.s^n := by
  induction n with
  | zero => simp [atRoot,Trip.one,Second.power]
  | succ n ih =>
    rw [Second.power,pow_succ,← ih]
    simp only [atRoot,Second.step]
    push_cast
    linear_combination -((Second.power n).c:ℝ) * R.es

theorem at_zero (R : Roots) (x : Trip) (he : atRoot x R.r = 0) :
    x.a = 0 ∧ x.b = 0 ∧ x.c = 0 := by
  obtain ⟨a,b,c⟩ := x
  apply norm_zero
  suffices h : ((Trip.mk a b c).norm:ℝ) = 0 by exact_mod_cast h
  simp only [atRoot,Trip.norm] at he ⊢
  push_cast
  linear_combination
    ((a:ℝ)^2+2*a*c-b^2-b*c+c^2+(-a*b+c^2)*R.r+(-a*c+b^2-c^2)*R.r^2) * he -
    (-2*(a:ℝ)*b*c+b^3-b*c^2+c^3+R.r*(-(a:ℝ)*c^2+b^2*c-c^3)) * R.er

set_option maxHeartbeats 800000 in
theorem char_a (R : Roots) (x : Trip) :
    (atRoot x R.r)^3 - traceA x*(atRoot x R.r)^2 + quadA x*atRoot x R.r = x.norm := by
  obtain ⟨a,b,c⟩ := x
  simp only [traceA,quadA,Trip.norm,atRoot]
  push_cast
  linear_combination ((b:ℝ)^3+3*b*c^2*R.r^2-b*c^2+c^3*R.r^3+c^3+
    R.r*(3*b^2*c-c^3)) * R.er

set_option maxHeartbeats 800000 in
theorem char_b (R : Roots) (x : Trip) :
    (atRoot x R.s)^3 - traceB x*(atRoot x R.s)^2 + quadB x*atRoot x R.s = Second.norm x := by
  obtain ⟨a,b,c⟩ := x
  simp only [traceB,quadB,Second.norm,atRoot]
  push_cast
  linear_combination ((b:ℝ)^3+b^2*c+c^3*R.s^3+c^3+R.s^2*(3*b*c^2+c^3)+
    R.s*(3*b^2*c+2*b*c^2)) * R.es

end CubicMin.Height
