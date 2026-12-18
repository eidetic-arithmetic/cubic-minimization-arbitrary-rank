import CubicArithmeticBeyondMinimization.Part2_Core.CubicInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Int.ModEq

/-! Elementary descent in the positive cone of the cubic order with θ³ = θ + 1. -/

set_option autoImplicit false
namespace CubicMin.Hard


@[ext] structure Trip where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

namespace Trip

def one : Trip := ⟨1, 0, 0⟩
def nn (x : Trip) : Prop := 0 ≤ x.a ∧ 0 ≤ x.b ∧ 0 ≤ x.c

def norm (x : Trip) : ℤ :=
  x.a^3 + 2*x.a^2*x.c - x.a*x.b^2 - 3*x.a*x.b*x.c +
  x.a*x.c^2 + x.b^3 - x.b*x.c^2 + x.c^3

def step (x : Trip) : Trip := ⟨x.c, x.a + x.c, x.b⟩
def prod (x y : Trip) : Trip :=
  ⟨x.a*y.a + x.b*y.c + x.c*y.b,
   x.a*y.b + x.b*y.a + x.b*y.c + x.c*y.b + x.c*y.c,
   x.a*y.c + x.b*y.b + x.c*y.a + x.c*y.c⟩

def power : ℕ → Trip
  | 0 => one
  | k+1 => step (power k)

theorem power_add (i j : ℕ) : power (i+j) = prod (power i) (power j) := by
  induction j with
  | zero => ext <;> simp [power, one, prod]
  | succ j ih =>
    rw [← Nat.add_assoc, power, ih, power]
    ext <;> simp only [prod, step] <;> ring

theorem norm_step (x : Trip) : x.step.norm = x.norm := by
  unfold norm step
  simp only
  ring

theorem power_data (k : ℕ) : (power k).nn ∧ (power k).norm = 1 := by
  induction k with
  | zero => simp [power, nn, norm, one]
  | succ k ih =>
    rw [power, norm_step]
    exact ⟨⟨ih.1.2.2, add_nonneg ih.1.1 ih.1.2.2, ih.1.2.1⟩, ih.2⟩

theorem norm_rigid (a b c : ℤ) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha : b < a) :
    1 ≤ (Trip.mk a b c).norm ∧ ((Trip.mk a b c).norm = 1 → Trip.mk a b c = one) := by
  have htail : 0 ≤ b^3 - b^2*c + c^3 := by
    rcases le_total b c with h|h
    · have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h 2) hc
      linarith [show 0 ≤ b^3 by positivity]
    · have := mul_le_mul_of_nonneg_left h (sq_nonneg b)
      linarith [show 0 ≤ c^3 by positivity]
  obtain ⟨d, rfl⟩ := exists_add_of_le (show b + 1 ≤ a by omega)
  have hd : 0 ≤ d := by omega
  have h : 1+b+c+d ≤ (Trip.mk (b+1+d) b c).norm := by
    calc
      _ ≤ (1+b+c+d) + (b^3 - b^2*c + c^3) := le_add_of_nonneg_right htail
      _ ≤ _ := by
        simp only [norm]
        rw [← sub_nonneg]
        ring_nf
        positivity
  refine ⟨by omega, fun e => ?_⟩
  ext <;> simp only [one] <;> omega

theorem classify (x : Trip) (hx : x.nn) (hne : x.a + x.b + x.c ≠ 0) :
    1 ≤ x.norm ∧ (x.norm = 1 → ∃ k, x = power k) := by
  let a := x.a
  let b := x.b
  let c := x.c
  obtain ⟨ha,hb,hc⟩ := hx
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  change 0 ≤ c at hc
  change a + b + c ≠ 0 at hne
  by_cases h : b < a
  · have e := norm_rigid a b c hb hc h
    exact ⟨e.1, fun hs => ⟨0, e.2 hs⟩⟩
  · let u : Trip := ⟨b-a, c, a⟩
    have eu : u.step = x := by ext <;> simp [step, u, a, b, c]
    have ih := classify u ⟨by show 0 ≤ b-a; omega, hc, ha⟩ (by
      change b-a+c+a ≠ 0
      omega)
    rw [← eu, norm_step]
    exact ⟨ih.1, fun hs => by
      obtain ⟨k, rfl'⟩ := ih.2 hs
      exact ⟨k+1, congrArg step rfl'⟩⟩
termination_by (3*x.a+4*x.b+5*x.c).toNat
decreasing_by
  simp only [u, a, b, c] at *
  omega

end Trip

end CubicMin.Hard
