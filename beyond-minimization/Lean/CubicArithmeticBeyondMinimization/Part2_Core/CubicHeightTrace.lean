import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightStable

/-! The two chosen real roots and uniform trace estimates on both cubic orders. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard Real


def traceA (x : Trip) : ℤ := 3*x.a + 2*x.c
def traceB (x : Trip) : ℤ := 3*x.a + x.b + x.c

structure Roots where
  r : ℝ
  s : ℝ
  rlo : 13/10 ≤ r
  rhi : r ≤ 14/10
  er : r^3 = r+1
  slo : 14/10 ≤ s
  shi : s ≤ 15/10
  es : s^3 = s^2+1

theorem roots_exist : Nonempty Roots := by
  obtain ⟨r,⟨h1,h2⟩,he⟩ := intermediate_value_Icc (a := (13:ℝ)/10) (b := 14/10)
    (f := fun x => x^3-x-1) (by norm_num) (by fun_prop)
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num, by norm_num⟩)
  obtain ⟨s,⟨h3,h4⟩,he'⟩ := intermediate_value_Icc (a := (14:ℝ)/10) (b := 15/10)
    (f := fun x => x^3-x^2-1) (by norm_num) (by fun_prop)
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num, by norm_num⟩)
  exact ⟨⟨r,s,h1,h2,by linarith,h3,h4,by linarith⟩⟩

namespace Roots

noncomputable def a (R : Roots) : ℝ := log R.r
noncomputable def b (R : Roots) : ℝ := log R.s

variable (R : Roots)

theorem a_pos : 0 < R.a := log_pos (by linarith [R.rlo])
theorem b_pos : 0 < R.b := log_pos (by linarith [R.slo])

theorem trace_first (i : ℕ) :
    |(traceA (Trip.power i):ℝ) - exp (i*R.a)| ≤ 2 := by
  have lo := R.rlo
  have hi := R.rhi
  have he : R.r*(R.r^2-1) = 1 := by linarith [R.er]
  rw [a, exp_nat_mul,exp_log (by linarith : 0 < R.r)]
  refine stable (a := R.r) (b := R.r^2-1) (by nlinarith) (by nlinarith)
    (by nlinarith) (fun k => ↑(traceA (Trip.power k))) ?_ ?_ ?_ ?_ i
  · norm_num [Trip.power,Trip.one,traceA]
  · norm_num [Trip.power,Trip.one,Trip.step,traceA]
  · norm_num [Trip.power,Trip.one,Trip.step,traceA]
    ring
  intro k
  rw [he, sub_self, show R.r*R.r-(R.r^2-1) = 1 by ring]
  simp only [Trip.power,Trip.step,traceA]
  push_cast
  ring

theorem trace_second (i : ℕ) :
    |(traceB (Second.power i):ℝ) - exp (i*R.b)| ≤ 2 := by
  have lo := R.slo
  have hi := R.shi
  have he : R.s*(R.s^2-R.s) = 1 := by linarith [R.es]
  rw [b, exp_nat_mul, exp_log (by linarith : 0 < R.s)]
  refine stable (a := R.s-1) (b := R.s^2-R.s) (by nlinarith) (by nlinarith)
    (by nlinarith) (fun k => ↑(traceB (Second.power k))) ?_ ?_ ?_ ?_ i
  · norm_num [Second.power,Trip.one,traceB]
  · norm_num [Second.power,Trip.one,Second.step,traceB]
  · norm_num [Second.power,Trip.one,Second.step,traceB]
    ring
  intro k
  rw [he, show R.s-(R.s-1) = 1 by ring, show R.s*(R.s-1)-(R.s^2-R.s) = 0 by ring]
  simp only [Second.power,Second.step,traceB]
  push_cast
  ring

end Roots

end CubicMin.Height
