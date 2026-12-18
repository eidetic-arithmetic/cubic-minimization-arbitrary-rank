import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightGap

/-! In the decoded cubic family every minimizing integer point needs a tower of bits. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard CubicMin.Hard.Trip Real


theorem tower_shift (m : ℕ) (x : ℝ) : tower m (exp x) = tower (m+1) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tower,ih]
    rfl

private theorem enough_period (R : Roots) (K : ℝ) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      K+2 ≤ (3/2:ℝ)^j ∧ K*(3/2:ℝ)^j ≤ period j * R.a := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max (2*K+2) (3*K/(14*R.a)))
  refine ⟨J,fun j hj => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (lt_of_lt_of_le hJ
    (show (J:ℝ) ≤ j by exact_mod_cast hj))
  have hpow := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/2 by norm_num) j
  rw [show (1:ℝ)+1/2 = 3/2 by norm_num] at hpow
  refine ⟨by linarith,?_⟩
  have hpow' := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/3 by norm_num) j
  rw [show (1:ℝ)+1/3 = 4/3 by norm_num] at hpow'
  have hp := R.a_pos
  have hK : K ≤ 14*R.a*(4/3)^j := by
    have h₂' := (div_lt_iff₀ (by positivity : 0 < 14*R.a)).mp h₂
    linarith [mul_le_mul_of_nonneg_left hpow' hp.le]
  refine (mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ (3/2:ℝ)^j)).trans_eq ?_
  rw [mul_assoc, ← mul_pow, show (4/3:ℝ)*(3/2) = 2 by norm_num]
  unfold period
  push_cast
  ring

namespace Stack

variable {j m : ℕ}

def raw : {m : ℕ} → Stack m → Trip
  | _, .base w => w
  | _, .put w _ _ => w

/-- Maximum absolute value of two of the actual integer coordinates. -/
def magnitude (s : Stack m) : ℤ := max |s.raw.a| |s.raw.c|

theorem mag_nonneg (s : Stack m) : 0 ≤ s.magnitude :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem trace_cost (s : Stack m) (j : ℕ) :
    s.X j + 2 ≤ 20*2^j*(2+s.magnitude) := by
  have e : s.head j = first j s.raw := by cases s <;> rfl
  have ha : s.raw.a ≤ s.magnitude := (le_abs_self _).trans (le_max_left _ _)
  have hc : s.raw.c ≤ s.magnitude := (le_abs_self _).trans (le_max_right _ _)
  have hp : (1:ℤ) ≤ 2^j := one_le_pow₀ (by norm_num)
  rw [X,e]
  simp only [traceA,first,shift,one,dyad]
  linarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (2:ℤ)^j),
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (2:ℤ)^j)]

private theorem log_cost (R : Roots) (s : Stack m) {n : ℕ} (e : s.head j = power n) :
    n*R.a ≤ 19+j+log (2+(s.magnitude:ℝ)) := by
  have hp := R.trace_first n
  rw [← e] at hp
  change |(s.X j:ℝ)-exp (n*R.a)| ≤ 2 at hp
  have h₀ : (0:ℝ) ≤ s.magnitude := by exact_mod_cast mag_nonneg s
  have hu : (s.X j:ℝ) + 2 ≤ 20*2^j*(2+(s.magnitude:ℝ)) := by
    exact_mod_cast trace_cost s j
  have h := log_le_log (exp_pos (n*R.a))
    ((show exp (n*R.a) ≤ (s.X j:ℝ)+2 by linarith [(abs_le.mp hp).1]).trans hu)
  rw [log_exp, log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow] at h
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) j)]

noncomputable def rate : ℝ := log (3/2) / 150

theorem rate_pos : 0 < rate :=
  div_pos (log_pos (by norm_num : (1:ℝ) < 3/2)) (by norm_num)

theorem seed_eq (j : ℕ) : exp (j * rate)^150 = (3/2:ℝ)^j := by
  have e : exp (j*rate)^150 = exp ((150:ℝ)*(j*rate)) := by
    simpa only [Nat.cast_ofNat] using (exp_nat_mul (j*rate) 150).symm
  rw [e,show (150:ℝ)*(j*rate) = j*log (3/2) by unfold rate; ring,
    exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 3/2)]

set_option maxRecDepth 4096 in
theorem output_of_weak {R : Roots} {C : ℝ} (hlog : Weak R C) (hc : 1 ≤ C) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ m : ℕ, ∀ s : Stack m, s.rows j →
      s.value j = 2*(m:ℤ)+1 →
      tower (m+1) (j*rate) ≤ log (2+(s.magnitude:ℝ)) := by
  let K := C*151^150+64
  have hk : 68 ≤ K := by
    have ha : (4:ℝ) ≤ 151^150 := by norm_num
    have h := mul_le_mul hc ha (by norm_num) (by linarith : 0 ≤ C)
    unfold K
    linarith
  obtain ⟨J,hJ⟩ := enough_period R ((K+2)^150)
  refine ⟨J,fun j hj m s hrow hmin => ?_⟩
  obtain ⟨ht,hp⟩ := hJ j hj
  have et : K+2 ≤ exp (j*rate) := by
    by_contra! e
    have h := pow_le_pow_left₀ (exp_pos _).le e.le 150
    rw [seed_eq] at h
    exact (not_lt_of_ge (ht.trans h)) (lt_add_of_pos_right _ (by norm_num))
  have ep : K*exp (j*rate)^150 ≤ period j * R.a := by
    rw [seed_eq]
    have hk' : K ≤ (K+2)^150 := by
      have h := pow_le_pow_right₀ (show 1 ≤ K+2 by linarith only [hk]) (show 1 ≤ 150 by decide)
      rw [pow_one] at h
      exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans h
    exact (mul_le_mul_of_nonneg_right hk' (by positivity)).trans hp
  clear ht hp hJ
  obtain ⟨n,en,_,hh⟩ := barrier hlog hc (le_refl K) et ep hrow hmin
  have hn : n ≠ 0 := by
    intro hn
    subst n
    have hsize := (bounds hrow).1.trans (bounds hrow).2
    norm_num [X,en,power,one,traceA] at hsize
  have hzero : (0:ℝ) ≤ s.prev j := by exact_mod_cast
    (show 0 ≤ s.prev j by linarith [(bounds hrow).1])
  have h := hh 0 0 (dvd_zero _) (Ne.symm hn) (by
    simp only [Nat.cast_zero,zero_mul,sub_zero,abs_zero]
    exact mul_nonneg (by norm_num) hzero)
  simp only [Nat.cast_zero,zero_mul,sub_zero] at h
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) R.a_pos.le)] at h
  rw [← tower_shift]
  have hpow := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/2 by norm_num) j
  rw [show (1:ℝ)+1/2 = 3/2 by norm_num] at hpow
  have hle := start_le m (exp (j*rate))
  have hmag := pow_le_pow_left₀ (exp_pos _).le hle 150
  rw [seed_eq] at hmag
  have h₁ : 1 ≤ tower m (exp (j*rate)) := by linarith only [hk,et,hle]
  have h₂ := pow_le_pow_right₀ h₁ (show 1 ≤ 150 by decide)
  rw [pow_one] at h₂
  have hu := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ tower m (exp (j*rate))^150 by positivity)
  linarith only [h,hmag,hpow,h₂,hu,log_cost R s en,Nat.cast_nonneg (α := ℝ) j]

/-- Every minimizing point has a long coordinate. The constant and the input threshold
are independent of the number of pairs. No external arithmetic statements are assumed. -/
theorem output :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ m : ℕ, ∀ s : Stack m, s.rows j →
      s.value j = 2*(m:ℤ)+1 →
      tower (m+1) (j*rate) ≤ log (2+(s.magnitude:ℝ)) := by
  obtain ⟨R⟩ := roots_exist
  exact output_of_weak (weak R) cost_ge

end Stack

end CubicMin.Height
