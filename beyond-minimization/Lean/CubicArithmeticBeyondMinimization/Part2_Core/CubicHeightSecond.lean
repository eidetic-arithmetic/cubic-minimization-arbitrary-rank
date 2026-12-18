import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardPeriod
import Mathlib.Tactic.LinearCombination

/-! A second cubic order. Nonnegative norm-one triples are exactly the powers of δ³ = δ² + 1. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard


namespace Second

def norm (x : Trip) : ℤ :=
  x.a^3 + x.a^2*x.b + x.a^2*x.c - 3*x.a*x.b*x.c -
    2*x.a*x.c^2 + x.b^3 + x.b^2*x.c + x.c^3

def step (x : Trip) : Trip := ⟨x.c, x.a, x.b+x.c⟩

def power : ℕ → Trip
  | 0 => Trip.one
  | k+1 => step (power k)

theorem norm_step (x : Trip) : norm (step x) = norm x := by
  simp only [norm,step]
  ring

theorem power_data (k : ℕ) : (power k).nn ∧ norm (power k) = 1 := by
  induction k with
  | zero => simp [power, Trip.nn, norm, Trip.one]
  | succ k ih =>
    rw [power, norm_step]
    exact ⟨⟨ih.1.2.2, ih.1.1, add_nonneg ih.1.2.1 ih.1.2.2⟩, ih.2⟩

private theorem tail_nonneg (b c z : ℤ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hz : 0 ≤ z) :
    0 ≤ b^3 + c*(b-c)^2 + 3*c^2*z - b*c*z + b*z^2 := by
  by_cases h : b ≤ 3*c
  · have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ c*z by positivity)
    linarith [show 0 ≤ b^3 + c*(b-c)^2 + b*z^2 by positivity]
  rcases le_total z c with h'|h'
  · have hcz : c*z ≤ b*b := mul_le_mul (by omega) (by omega) hz hb
    have hk := mul_le_mul_of_nonneg_left hcz hb
    linarith [show 0 ≤ c*(b-c)^2 + 3*c^2*z + b*z^2 by positivity]
  · have hk := mul_le_mul_of_nonneg_right h' (show 0 ≤ b*z by positivity)
    linarith [show 0 ≤ b^3 + c*(b-c)^2 + 3*c^2*z by positivity]

theorem norm_rigid (a b c : ℤ) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha : c < a) :
    1 ≤ norm ⟨a,b,c⟩ ∧ (norm ⟨a,b,c⟩ = 1 → Trip.mk a b c = Trip.one) := by
  obtain ⟨d, rfl⟩ := exists_add_of_le (show c + 1 ≤ a by omega)
  have hd : 0 ≤ d := by omega
  have h : 1 + d + c ≤ norm ⟨c+1+d,b,c⟩ := by
    have ht := tail_nonneg b c (1+d) hb hc (by omega)
    simp only [norm]
    linarith [show 0 ≤ 2*d + 3*d^2 + d^3 + 3*c + 8*c*d + 4*c*d^2 by positivity]
  refine ⟨by omega, fun he => ?_⟩
  have hd' : d = 0 := by omega
  have hc' : c = 0 := by omega
  subst d c
  have hb' : b = 0 := by
    norm_num [norm] at he
    linarith [show 0 ≤ b^3 by positivity]
  subst b
  decide

theorem classify (x : Trip) (hx : x.nn) (hne : x.a+x.b+x.c ≠ 0) :
    1 ≤ norm x ∧ (norm x = 1 → ∃ k, x = power k) := by
  let a := x.a
  let b := x.b
  let c := x.c
  obtain ⟨ha,hb,hc⟩ := hx
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  change 0 ≤ c at hc
  change a + b + c ≠ 0 at hne
  by_cases h : c < a
  · have e := norm_rigid a b c hb hc h
    exact ⟨e.1, fun hs => ⟨0, e.2 hs⟩⟩
  · let u : Trip := ⟨b,c-a,a⟩
    have eu : step u = x := by ext <;> simp [step,u,a,b,c]
    have ih := classify u ⟨hb, by show 0 ≤ c-a; omega, ha⟩ (by
      change b+(c-a)+a ≠ 0
      omega)
    rw [← eu, norm_step]
    exact ⟨ih.1, fun hs => by
      obtain ⟨k, hk⟩ := ih.2 hs
      exact ⟨k+1, congrArg step hk⟩⟩
termination_by (3*x.a+4*x.b+5*x.c).toNat
decreasing_by
  simp only [u,a,b,c] at *
  omega

end Second

end CubicMin.Height
