import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightSecond
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Simultaneously large positive multiples of two real periods can be chosen arbitrarily close. -/

set_option autoImplicit false
namespace CubicMin.Height



private theorem approx {x ε : ℝ} (hx : 0 < x) (he : 0 < ε) :
    ∃ k j : ℕ, 0 < k ∧ 0 < j ∧ |k*x-j| < ε := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min he hx)
  obtain ⟨j,k,hk,_,h⟩ := Real.exists_int_int_abs_mul_sub_le x (Nat.succ_pos n)
  have hlt : |k*x-j| < min ε x := by
    apply lt_of_le_of_lt h
    apply lt_of_le_of_lt _ hn
    apply one_div_le_one_div_of_le (by positivity)
    rw [Nat.cast_succ]
    linarith
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hj : (0:ℝ) < j := by
    have h2 := (abs_lt.mp (lt_min_iff.mp hlt).2).2
    nlinarith
  have hj' : 0 < j := by exact_mod_cast hj
  refine ⟨k.toNat,j.toNat,by omega, by omega, ?_⟩
  have ek : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk.le
  have ej : (j.toNat:ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj'.le
  rw [ek,ej]
  exact (lt_min_iff.mp hlt).1

theorem close {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (P d : ℕ) (hd : 0 < d) :
    ∃ n m : ℕ, d ∣ n ∧ P < n ∧ P < m ∧ |n*a-m*b| < ε := by
  let s := d*(P+1)
  have hs : P < s := Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ hd)
  have hp : 0 < (s:ℝ)*b := mul_pos (by exact_mod_cast (show 0 < s by omega)) hb
  obtain ⟨k,j,hk,hj,h⟩ :=
    approx (div_pos ha hb) (div_pos he hp)
  refine ⟨s*k,s*j,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
    lt_of_lt_of_le hs (Nat.le_mul_of_pos_right _ hk),
    lt_of_lt_of_le hs (Nat.le_mul_of_pos_right _ hj), ?_⟩
  rw [Nat.cast_mul s k,Nat.cast_mul s j,
    show (s:ℝ)*k*a-s*j*b = (k*(a/b)-j)*(s*b) by field_simp,
    abs_mul, abs_of_pos hp]
  exact (lt_div_iff₀ hp).mp h

end CubicMin.Height
