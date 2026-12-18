import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardNorm
import Mathlib.Tactic.IntervalCases

/-! The exact dyadic period and its first order term in all three coordinates. -/

set_option autoImplicit false
namespace CubicMin.Hard
namespace Trip


def scale (H : ℤ) (w : Trip) : Trip := ⟨1 + H*w.a, H*w.b, H*w.c⟩
def join (H : ℤ) (w h : Trip) : Trip :=
  ⟨w.a + h.a + H*(w.prod h).a,
   w.b + h.b + H*(w.prod h).b,
   w.c + h.c + H*(w.prod h).c⟩

def dyad (j : ℕ) : ℤ := 4 * 2^j
def period (j : ℕ) : ℕ := 14 * 2^j

theorem dyad_pos (j : ℕ) : 0 < dyad j := by unfold dyad; positivity

theorem dyad_succ (j : ℕ) : dyad (j+1) = dyad j * 2 := by
  simp only [dyad, pow_succ, mul_assoc]

theorem period_succ (j : ℕ) : period (j+1) = period j + period j := by
  simp only [period, pow_succ]
  ring

theorem scale_inj {H : ℤ} (h : 0 < H) : Function.Injective (scale H) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ he
  simpa [scale, mul_right_inj' h.ne'] using he

theorem prod_scale (H : ℤ) (w h : Trip) :
    prod (scale H w) (scale H h) = scale H (join H w h) := by
  ext <;> simp only [scale, join, prod] <;> ring

theorem step_scale (k j : ℕ) (h : Trip)
    (he : power (period j) = scale (dyad j) h) :
    ∃ w, power (k*period j) = scale (dyad j) w ∧
       w.a ≡ (k:ℤ)*h.a [ZMOD dyad j] ∧
       w.b ≡ (k:ℤ)*h.b [ZMOD dyad j] ∧
       w.c ≡ (k:ℤ)*h.c [ZMOD dyad j] := by
  induction k with
  | zero =>
    refine ⟨⟨0,0,0⟩, ?_, ?_⟩ <;> simp [power, one, scale]
  | succ k ih =>
    obtain ⟨w, hw, ha, hb, hc⟩ := ih
    refine ⟨join (dyad j) w h, ?_, ?_, ?_, ?_⟩
    · rw [Nat.succ_mul, power_add, hw, he, prod_scale]
    all_goals
      simp only [join, Nat.cast_succ, add_mul, one_mul]
      apply Int.ModEq.trans _ (Int.ModEq.add (by assumption) (Int.ModEq.refl _))
      rw [Int.modEq_iff_dvd, sub_add_cancel_left]
      exact dvd_neg.mpr (dvd_mul_right _ _)

def valid (h : Trip) : Prop := 2 ∣ h.a ∧ 2 ∣ h.b ∧ 2 ∣ h.c - 1

theorem generator (j : ℕ) : ∃ h, power (period j) = scale (dyad j) h ∧ valid h := by
  induction j with
  | zero =>
    refine ⟨⟨2,4,3⟩, ?_, ?_⟩
    · decide
    · simp [valid]
  | succ j ih =>
    obtain ⟨h, he, ha, hb, hc⟩ := ih
    let r := prod h h
    let u := 2 * (2:ℤ)^j
    refine ⟨⟨h.a+u*r.a, h.b+u*r.b, h.c+u*r.c⟩, ?_, ?_⟩
    · rw [period_succ, power_add, he, prod_scale, dyad_succ]
      ext <;> simp only [dyad, scale, join, r, u] <;> ring
    · simp only [valid, u]
      rw [add_sub_right_comm]
      exact ⟨dvd_add ha (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
             dvd_add hb (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
             dvd_add hc (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)⟩

theorem base_period (n : ℕ) (w : Trip) (hw : power n = scale 4 w) : 14 ∣ n := by
  have h14 : power 14 = scale 4 ⟨2,4,3⟩ := by decide
  obtain ⟨v,hv,_⟩ := step_scale (n/14) 0 ⟨2,4,3⟩ h14
  change power (n/14*14) = scale 4 v at hv
  have hsum : n/14*14 + n%14 = n := by omega
  have hp : prod (scale 4 v) (power (n%14)) = scale 4 w := by
    rw [← hv, ← power_add, hsum, hw]
  suffices h : n%14 = 0 from Nat.dvd_of_mod_eq_zero h
  have hk : n%14 < 14 := by omega
  generalize n%14 = k at hp hk ⊢
  interval_cases k
  · rfl
  all_goals
    norm_num [power, one, step, scale, prod] at hp
    omega

theorem exact_period (n j : ℕ) (w : Trip) (hw : power n = scale (dyad j) w) :
    period j ∣ n := by
  induction j generalizing w with
  | zero => exact base_period n w hw
  | succ j ih =>
    rw [dyad_succ] at hw
    have hw' : power n = scale (dyad j) ⟨2*w.a, 2*w.b, 2*w.c⟩ := by
      rw [hw]
      ext <;> simp [scale, mul_assoc]
    obtain ⟨k,rfl⟩ := ih _ hw'
    obtain ⟨h,he,_,_,hc⟩ := generator j
    obtain ⟨v,hv,_,_,hv'⟩ := step_scale k j h he
    rw [mul_comm] at hw'
    have hvv := scale_inj (dyad_pos j) (hv.symm.trans hw')
    have hm : (2:ℤ) ∣ dyad j := dvd_mul_of_dvd_left (by decide) _
    have hp := (Int.ModEq.of_dvd hm hv').dvd
    rw [hvv] at hp
    simp only at hp
    obtain ⟨t,ht⟩ := hc
    have heven : (2:ℤ) ∣ k := by
      have hh : (k:ℤ)*h.c = k+2*(k*t) := by rw [show h.c = 2*t+1 by omega]; ring
      omega
    obtain ⟨l,rfl'⟩ := (show (2:ℕ) ∣ k by exact_mod_cast heven)
    refine ⟨l, ?_⟩
    rw [rfl', period_succ]
    ring

end Trip

end CubicMin.Hard
