import GridRowFrames

/-! The symbolic row cap dominates both bounds required by the arithmetic reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace GridRow

open EffectiveSubspace.Arithmetic.Roth.Subspace

def aacExponent (s R d k : ℕ) : ℕ :=
  (16 * (s + R + 1)) ^ (3 * s + 70) *
    ((d + 1) ^ 7 * (k + 1) ^ 6 * (Nat.log 2 ((d + 1) * (k + 1)) + 1) ^ 7)

def outputHeight (s formHeightCap : ℕ) : ℕ := 4 ^ s * (s + 1) ^ 2 * (1 + formHeightCap)

def rowShift (s d k formHeightCap discrCap : ℕ) : ℕ :=
  max (aacExponent s (s * d) d k + Nat.clog 2 (2 * (1 + formHeightCap + discrCap)))
    (Nat.clog 2 (Nat.clog 2 d + 2 * (s + 1) * d * outputHeight s formHeightCap))

/-- The exact natural cap whose unevaluated representation is stored by the implementation. -/
def rowCap (s d k formHeightCap discrCap : ℕ) : ℕ :=
  2 ^ (2 ^ rowShift s d k formHeightCap discrCap)

private theorem exp_nat_le_two_pow (N : ℕ) : Real.exp (N : ℝ) ≤ ((2 ^ (2 * N) : ℕ) : ℝ) := by
  rw [Nat.cast_pow, pow_mul, show (N : ℝ) = (N : ℝ) * 1 by ring, Real.exp_nat_mul]
  have h_exp : Real.exp 1 ≤ (2 : ℝ) ^ 2 := Real.exp_one_lt_three.le.trans (by norm_num)
  exact pow_le_pow_left₀ (Real.exp_pos 1).le h_exp _

theorem rowCap_small (s d k formHeightCap discrCap : ℕ) :
    Real.exp (singleBound s (s * d) d k * (1 + (formHeightCap : ℝ) + discrCap)) ≤
      (rowCap s d k formHeightCap discrCap : ℝ) := by
  let e := aacExponent s (s * d) d k
  let factor := 1 + formHeightCap + discrCap
  have he : singleBound s (s*d) d k = 2 ^ e := rfl
  have hcast : (singleBound s (s*d) d k : ℝ) * (1 + (formHeightCap : ℝ) + discrCap) =
      (((2 ^ e) * factor : ℕ) : ℝ) := by
    rw [he]
    unfold factor
    push_cast
    rfl
  rw [hcast]
  apply (exp_nat_le_two_pow _).trans
  have h : 2 * (2 ^ e * factor) ≤ 2 ^ rowShift s d k formHeightCap discrCap := calc
    _ = 2 ^ e * (2 * factor) := by ring
    _ ≤ 2 ^ e * 2 ^ Nat.clog 2 (2 * factor) :=
      Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
    _ = 2 ^ (e + Nat.clog 2 (2 * factor)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) h)

theorem rowCap_large (s d k formHeightCap discrCap : ℕ) :
    traceLimit d s (d * outputHeight s formHeightCap) ≤ rowCap s d k formHeightCap discrCap := by
  let b := d * outputHeight s formHeightCap
  have hpow : (3 ^ b : ℕ) ^ s * 3 ^ b ≤ 2 ^ (2 * (s + 1) * b) := calc
    _ = (3 ^ b) ^ (s+1) := (pow_succ ..).symm
    _ ≤ (4 ^ b) ^ (s+1) := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) _) _
    _ = _ := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul]; congr 1; ring
  have hside : Nat.clog 2 d + 2 * (s + 1) * b ≤ 2 ^ rowShift s d k formHeightCap discrCap := by
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by
      unfold rowShift
      rw [show 2 * (s + 1) * b = 2 * (s + 1) * d * outputHeight s formHeightCap by
        unfold b; ring]
      exact le_max_right _ _)
  calc
    traceLimit d s b ≤ 2 ^ Nat.clog 2 d * 2 ^ (2 * (s + 1) * b) :=
      Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) hpow
    _ = 2 ^ (Nat.clog 2 d + 2 * (s + 1) * b) := (pow_add ..).symm
    _ ≤ rowCap s d k formHeightCap discrCap := Nat.pow_le_pow_right (by decide) hside

#print axioms rowCap_small
#print axioms rowCap_large

end GridRow
