import Squares.Budget

/-! Integer amplification. Only the last two downward steps are needed
to make the multiplier large. Earlier approximate steps cannot decrease it. -/
namespace Squares

variable {x m B : ℤ}

theorem multiple_zero {a b : ℤ} (h : |a*b| < a) : b = 0 := by
  by_contra hb
  have hb' : 1 ≤ |b| := abs_pos.mpr hb
  have ha := le_trans (le_abs_self a) (le_mul_of_one_le_right (abs_nonneg a) hb')
  rw [abs_mul] at h
  exact h.not_ge ha

theorem prod_budget {a b : ℤ} (ha : a^2 ≤ B) (hb : b^2 ≤ B) : |a*b| ≤ B := by
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (a+b)]
  · nlinarith [sq_nonneg (a-b)]

theorem bigMultiplier {d : ℕ} (hd : 2 ≤ d) (hx : 1 ≤ x) (hb : 0 ≤ B) (hsize : 16*B ≤ x)
    (h : ℕ → ℤ) (htop : h d = 1)
    (hstep : ∀ j, j < d → x * h (j+1) - 3*B ≤ h j)
    (hend : h 0 - 2*B ≤ m) : (x+4)*B < m := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, d = r + 2 := ⟨d-2, by omega⟩
  subst d
  have margin : (4*x+9)*B < x^2 := by
    calc
      (4*x+9)*B ≤ 13*x*B := mul_le_mul_of_nonneg_right (by omega) hb
      _ = x*(13*B) := by ring
      _ < x^2 := by rw [sq]; exact mul_lt_mul_of_pos_left (by omega) (by omega)
  have first := hstep (r+1) (by omega)
  rw [htop] at first
  have second := hstep r (by omega)
  have start : (x+6)*B < h r := by
    have hp := mul_le_mul_of_nonneg_left first (show 0 ≤ x by omega)
    nlinarith only [margin, hp, second]
  have monotone_step {y : ℤ} (hy : (x+6)*B < y) : y ≤ x*y - 3*B := by
    have h0 : 3*B ≤ (x+6)*B := mul_le_mul_of_nonneg_right (by omega) hb
    have hy0 : 0 ≤ y := by omega
    by_cases hB : B = 0
    · subst B
      simpa using le_mul_of_one_le_left hy0 hx
    · have h2 := mul_le_mul_of_nonneg_right (show 2 ≤ x by omega) hy0
      omega
  have below (k : ℕ) (hk : k ≤ r) : (x+6)*B < h (r-k) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      have hi := ih (by omega)
      have step := hstep (r-(k+1)) (by omega)
      rw [show r-(k+1)+1 = r-k by omega] at step
      exact (hi.trans_le (monotone_step hi)).trans_le step
  have h0 := below r le_rfl
  rw [Nat.sub_self] at h0
  nlinarith only [h0, hend]

theorem amplify {a b c d e q : ℤ} (hx : 1 ≤ x) (hm : (x+4)*B < m)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B) (he : |e| ≤ B)
    (identity : m*q = -a + b + c + d + x*e) : q = 0 := by
  have hxe := mul_le_mul_of_nonneg_left he (show 0 ≤ x by omega)
  rw [← abs_of_nonneg (show 0 ≤ x by omega)] at hxe
  rw [← abs_mul, abs_of_nonneg (show 0 ≤ x by omega)] at hxe
  apply multiple_zero (a := m)
  rw [identity]
  refine lt_of_le_of_lt ?_ hm
  rw [abs_le] at *
  constructor <;> nlinarith only [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2,
    hxe.1, hxe.2]

theorem three_errors {a b c q : ℤ} (hx : 1 ≤ x) (hsize : 16*B ≤ x)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B)
    (identity : x*q = -a+b+c) : q = 0 := by
  apply multiple_zero (a := x)
  rw [identity, abs_lt]
  rw [abs_le] at ha hb hc
  constructor <;> omega

theorem noCarry {a b c h g u v : ℤ} (hx : 1 ≤ x) (hsize : 16*B ≤ x)
    (ha : a^2 ≤ B) (hb : b^2 ≤ B) (hc : |c| ≤ B)
    (hrow : h - c - x*u = 0) (hbase : g - b - x*v = 0) (he : h = a*g) :
    u = a*v ∧ c = a*b := by
  have hmul : x * (u-a*v) = a*b-c := by linear_combination he - hrow + a * hbase
  have hprod := prod_budget ha hb
  have hsmall : |x * (u-a*v)| < x := by
    rw [hmul, abs_lt]
    rw [abs_le] at hc hprod
    constructor <;> omega
  have hzero := multiple_zero hsmall
  rw [hzero, mul_zero] at hmul
  exact ⟨sub_eq_zero.mp hzero, (sub_eq_zero.mp hmul.symm).symm⟩

end Squares
