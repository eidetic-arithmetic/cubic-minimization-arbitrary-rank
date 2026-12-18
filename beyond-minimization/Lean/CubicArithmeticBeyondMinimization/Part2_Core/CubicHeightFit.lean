import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightRows
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightClose
import Mathlib.Tactic.FieldSimp

/-! Trace windows hold for a sufficiently accurate common return after each prescribed displacement. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard CubicMin.Hard.Trip Real


theorem exp_near {v w ε : ℝ} (hh : ε ≤ 1/2) (h : |v-w| ≤ ε) :
    |exp v - exp w| ≤ 2*ε*exp v := by
  have he := (abs_nonneg _).trans h
  have hp := exp_pos v
  have hq := exp_pos w
  have e := add_one_le_exp (v-w)
  have f := add_one_le_exp (w-v)
  rw [exp_sub, le_div_iff₀ hq] at e
  rw [exp_sub, le_div_iff₀ hp] at f
  obtain ⟨h1,h2⟩ := abs_le.mp h
  have hb : exp w ≤ 2*exp v := by nlinarith
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hb he]
  · nlinarith

theorem fit {P Q F K x y z w ε : ℝ} (hw : 16 ≤ w) (hwz : w ≤ z)
    (hz : z ≤ K*w) (hk : 1 ≤ K) (hf : 20 ≤ F)
    (ht : |z-P| ≤ 2) (hx : |x-P*F| ≤ 2) (hy : |y-Q| ≤ 2)
    (he : |P*F-Q| ≤ 2*ε*(P*F)) (he' : ε ≤ 1/(16*F*K)) :
    8*z ≤ x ∧ |x-y| ≤ w ∧ x ≤ 4*F*z := by
  obtain ⟨ht1,ht2⟩ := abs_le.mp ht
  obtain ⟨hx1,hx2⟩ := abs_le.mp hx
  obtain ⟨hy1,hy2⟩ := abs_le.mp hy
  obtain ⟨h1,h2⟩ := abs_le.mp he
  have hP : 0 < P := by linarith
  have hF : 0 < F := by linarith
  have hK : 0 < K := by linarith
  have hε := (le_div_iff₀ (show 0 < 16*F*K by positivity)).mp he'
  have hsmall : 2*ε*(P*F) ≤ w/2 := by
    apply le_of_mul_le_mul_right _ hK
    linarith [mul_le_mul_of_nonneg_right hε hP.le]
  refine ⟨?_, abs_le.mpr ⟨by linarith,by linarith⟩, ?_⟩
  · nlinarith
  · have hu : P+1 ≤ 4*z := by linarith
    nlinarith

theorem big_step {a : ℝ} (ha : 0 < a) : ∃ P : ℕ, ∀ n : ℕ, P ≤ n → 20 ≤ exp (n*a) := by
  obtain ⟨P,hP⟩ := exists_nat_gt (20/a)
  have hpa := (div_lt_iff₀ ha).mp hP
  refine ⟨P,fun n hn => ?_⟩
  have hle : (P:ℝ)*a ≤ n*a := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ha.le
  linarith [add_one_le_exp (n*a)]

end CubicMin.Height
