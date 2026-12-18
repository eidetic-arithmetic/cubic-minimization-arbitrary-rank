import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardTrace

/-! One bounded multiplication uses six cubic norms and linear rows only. All later scales will be compiled as cubics too. -/

set_option autoImplicit false
namespace CubicMin.Hard
open Trip

def big (j : ℕ) : ℤ := 2 ^ (2^j : ℕ)

theorem big_gt (j : ℕ) : 1 < big j := by
  exact one_lt_pow₀ (by decide) (by positivity)

theorem big_succ (j : ℕ) : big (j+1) = big j ^ 2 := by
  unfold big
  rw [pow_succ (2 : ℕ), pow_mul]

def modulus (j : ℕ) : ℤ := dyad (2^(j+1))

theorem modulus_eq (j : ℕ) : modulus j = 4*big j ^ 2 := by
  rw [← big_succ]
  rfl

theorem exact_of_mod {a b c : ℤ} {j : ℕ} (ha : |a| ≤ big j) (hb : |b| ≤ big j)
    (hc : |c| ≤ big j) (hm : modulus j ∣ 2*(a*b-c)) : a*b = c := by
  have ht : |2*(a*b-c)| < modulus j := by
    rw [abs_mul, abs_of_nonneg (show (0:ℤ) ≤ 2 by decide), modulus_eq]
    have hu : |a*b| ≤ big j ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
    have he := big_gt j
    nlinarith [abs_sub (a*b) c]
  have ht' : |2*(a*b-c)| < |modulus j| := ht.trans_le (le_abs_self _)
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs (modulus j)] at ht'
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hm (Int.ofNat_lt.mp ht')
  omega

inductive Port
  | sum | left | right | inc | out | unit
deriving DecidableEq

instance : Fintype Port where
  elems := {.sum, .left, .right, .inc, .out, .unit}
  complete i := by cases i <;> decide

def entry (a b c : ℤ) : Port → ℤ
  | .sum => a+b
  | .left => a
  | .right => b
  | .inc => c+1
  | .out => c
  | .unit => 1

def readout (f : Port → ℤ) : ℤ :=
  f .sum - f .left - f .right - f .inc + f .out + f .unit

theorem readout_mod {f g : Port → ℤ} {l r m : ℤ}
    (h : ∀ i, l * f i ≡ r * g i [ZMOD m]) :
    l * readout f ≡ r * readout g [ZMOD m] := by
  simp only [readout, mul_add, mul_sub]
  exact (((((h .sum).sub (h .left)).sub (h .right)).sub (h .inc)).add (h .out)).add (h .unit)

theorem readout_sq (a b c : ℤ) : readout (fun i => entry a b c i ^ 2) = 2*(a*b-c) := by
  simp only [readout, entry]
  ring

theorem product_mod {a b c : ℤ} {j : ℕ} (Y : Port → Wire)
    (hc : ∀ i, (Y i).live (dyad j) (entry a b c i)) :
    dyad j ∣ readout (fun i => (Y i).t) ↔ dyad j ∣ 2*(a*b-c) := by
  obtain ⟨h, hh, hd⟩ := generator j
  have he := readout_mod (f := fun i => (Y i).t) (g := fun i => entry a b c i ^ 2)
    (fun i => Wire.read hh (hc i))
  rw [readout_sq] at he
  constructor
  · intro hx
    exact (two_coprime (quad_odd hd) j).dvd_of_dvd_mul_left
      (he.dvd_iff.mp (dvd_mul_of_dvd_right hx _))
  · intro hx
    exact (two_coprime hd.2.2 j).pow_right.dvd_of_dvd_mul_left
      (he.dvd_iff.mpr (dvd_mul_of_dvd_right hx _))

theorem product_iff {a b c : ℤ} {j : ℕ} (ha : |a| ≤ big j) (hb : |b| ≤ big j)
    (hc : |c| ≤ big j) :
    (∃ (Y : Port → Wire) (d : ℤ), (∀ i, (Y i).live (modulus j) (entry a b c i)) ∧
      readout (fun i => (Y i).t) = modulus j * d) ↔ a*b = c := by
  constructor
  · rintro ⟨Y,d,hY,he⟩
    exact exact_of_mod ha hb hc ((product_mod Y hY).mp ⟨d,he⟩)
  · intro he
    choose Y hY using fun i => Wire.exists_live (2^(j+1)) (entry a b c i)
    obtain ⟨d,hd⟩ := (product_mod Y hY).mpr (by simp [he])
    exact ⟨Y,d,hY,hd⟩

end CubicMin.Hard
