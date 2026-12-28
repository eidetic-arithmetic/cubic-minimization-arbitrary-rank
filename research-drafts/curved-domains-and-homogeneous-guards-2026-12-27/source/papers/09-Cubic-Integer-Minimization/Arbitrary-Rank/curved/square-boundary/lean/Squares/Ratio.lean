import Squares.Amplify

/-!
The earlier two-guard construction. B is a common integer error bound.
In particular the hypotheses below do *not* include X=(M²+1)ξ.
-/
namespace Squares.Digits

variable {X M ξ B : ℤ} {J : ℕ}

/-- Consequence of the two first-index reports and two column errors. -/
theorem edge_bound {p u v z z' z'' : ℤ} (hM : 1 ≤ M)
    (hp : |p-z| ≤ B) (hv : |z'+v-z''| ≤ B)
    (hz : |z-M*v| ≤ B) (hz' : |z'-M*p| ≤ B) (hz'' : |z''-X*u| ≤ B) :
    |(M^2+1)*v-X*u| ≤ 5*M*B := by
  have h1 := (abs_le.mp hp)
  have h2 := (abs_le.mp hv)
  have h3 := (abs_le.mp hz)
  have h4 := (abs_le.mp hz')
  have h5 := (abs_le.mp hz'')
  have hm : 0 ≤ M := by omega
  have hB : 0 ≤ B := le_trans (abs_nonneg _) hp
  have hMB := le_mul_of_one_le_left hB hM
  have a := mul_le_mul_of_nonneg_left (show -(2*B) ≤ p-M*v by omega) hm
  have b := mul_le_mul_of_nonneg_left (show p-M*v ≤ 2*B by omega) hm
  rw [abs_le]
  constructor <;> linarith only [h2.1, h2.2, h4.1, h4.2, h5.1, h5.2, a, b, hMB]

structure Scale (M ξ B : ℤ) : Prop where
  positive : 1 ≤ M
  error : 0 ≤ B
  small : 4096*B^2 ≤ M
  digit : ξ^2 ≤ 2*M

theorem Scale.margin (h : Scale M ξ B) : 5*M*B * (1+|ξ|) < M^2+1 := by
  have h1 := abs_le_square B
  rw [abs_of_nonneg h.error] at h1
  have h2 : 128*B*|ξ| ≤ 3*M := by
    have e := sq_nonneg (64*B-|ξ|)
    nlinarith only [e, sq_abs ξ, h.small, h.digit]
  have h3 : 5*B*(1+|ξ|) ≤ M := by linarith only [h1, h.small, h2, h.positive]
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ M by have := h.positive; omega)
  linarith only [h4]

theorem Scale.single (h : Scale M ξ B) : 5*M*B < M^2+1 :=
  lt_of_le_of_lt (le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg (by norm_num) (by have := h.positive; omega)) h.error)
    (le_add_of_nonneg_right (abs_nonneg ξ))) h.margin

/-- This is the first induction. A bound on the ratio error at index i
uses the *preceding* index. It cannot already use exactness of the ratio. -/
theorem powers (h : Scale M ξ B) (w : ℕ → ℤ) (z : w 0 = 1) (o : w 1 = ξ)
    {N : ℕ} (step : ∀ i ≤ N, |(M^2+1)*w (i+1)-X*w i| ≤ 5*M*B) :
    ∀ i ≤ N, w (i+1) = ξ^(i+1) ∧ |(X-(M^2+1)*ξ)*ξ^i| ≤ 5*M*B := by
  intro i hi
  induction i with
  | zero =>
    constructor
    · simpa using o
    · have he := step 0 hi
      rw [z, o, mul_one, abs_sub_comm] at he
      simpa using he
  | succ i ih =>
    obtain ⟨eq, prev⟩ := ih (by omega)
    have he := step (i+1) hi
    rw [eq] at he
    have prev' : |(X-(M^2+1)*ξ)*ξ^(i+1)| ≤ 5*M*B*|ξ| := by
      rw [pow_succ ξ i, ← mul_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_right prev (abs_nonneg ξ)
    have this : w (i+1+1) - ξ^(i+1+1) = 0 := by
      apply multiple_zero (a := M^2+1)
      rw [show (M^2+1)*(w (i+1+1) - ξ^(i+1+1)) =
          ((M^2+1)*w (i+1+1)-X*ξ^(i+1)) + (X-(M^2+1)*ξ)*ξ^(i+1) by ring]
      exact (abs_add_le _ _).trans_lt
        ((add_le_add he prev').trans_lt (by simpa [mul_add] using h.margin))
    have hw := sub_eq_zero.mp this
    refine ⟨hw, ?_⟩
    rw [hw, abs_sub_comm] at he
    convert he using 2
    ring

/-- The offset square is used only after recovery of the powers. -/
theorem larger {p : ℤ} (hm : 1 ≤ M) (h : 2 * (M-p^2)^2 ≤ M) :
    M < 4*p^2 := by
  by_contra! bad
  have a : 0 ≤ M - 4*p^2 := by omega
  have b : 0 ≤ 7*M-4*p^2 := by omega
  nlinarith only [mul_nonneg a b, h, hm, mul_le_mul_of_nonneg_left hm
    (show 0 ≤ M by omega)]

theorem Scale.large (h : Scale M ξ B) {p : ℤ} (hm : M < 4*p^2) :
    20*B < |p| := by
  by_contra! hbad
  have le := mul_self_le_mul_self (abs_nonneg _) hbad
  nlinarith only [le, sq_abs p, h.small, hm, sq_nonneg B]

theorem Scale.cube (h : Scale M ξ B) {p : ℤ} (hp : M < 4*p^2) :
    5*M*B < |p|^3 := by
  have hpos : 0 < |p| := by have := h.large hp; have := h.error; omega
  calc
    5*M*B ≤ 5*(4*p^2)*B := by
      have := mul_le_mul_of_nonneg_right hp.le h.error
      linarith only [this]
    _ = |p|^2 * (20*B) := by rw [sq_abs]; ring
    _ < |p|^2 * |p| := mul_lt_mul_of_pos_left (h.large hp) (by positivity)
    _ = _ := by ring

theorem ratio (h : Scale M ξ B) (w : ℕ → ℤ) (z : w 0 = 1) (o : w 1 = ξ)
    (hJ : 1 ≤ J) (step : ∀ i ≤ 3*J, |(M^2+1)*w (i+1)-X*w i| ≤ 5*M*B)
    (off : 2*(M - w (2*J))^2 ≤ M) :
    X = (M^2+1)*ξ ∧ M < 4*(ξ^J)^2 := by
  have hi := powers h w z o step
  have eq := (hi (2*J-1) (by omega)).1
  rw [show 2*J-1+1 = 2*J by omega] at eq
  rw [eq, Nat.mul_comm 2 J, pow_mul] at off
  have hp := larger h.positive off
  have he := (hi (3*J) le_rfl).2
  rw [Nat.mul_comm 3 J, pow_mul, mul_comm] at he
  have h0 : X-(M^2+1)*ξ = 0 := by
    apply multiple_zero (a := |ξ^J|^3)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ |ξ^J|^3)]
    rw [abs_mul, abs_pow] at he
    exact he.trans_lt (h.cube hp)
  exact ⟨sub_eq_zero.mp h0, hp⟩

theorem first_step (h : Scale M ξ B) (eq : X = (M^2+1)*ξ) {u v : ℤ}
    (edge : |(M^2+1)*v-X*u| ≤ 5*M*B) : v = ξ*u := by
  apply sub_eq_zero.mp
  apply multiple_zero (a := M^2+1)
  rw [mul_sub, ← mul_assoc, ← eq]
  exact edge.trans_lt h.single

theorem shifted (h : Scale M ξ B) (hp : M < 4*(ξ^J)^2) {q : ℤ}
    (hq : |ξ^J*q| ≤ 2*B) : q = 0 := by
  apply multiple_zero (a := |ξ^J|)
  rw [abs_mul, abs_abs]
  rw [abs_mul] at hq
  have := h.large hp
  have := h.error
  omega

theorem small_slot (hJ : 1 ≤ J) {u : ℤ} (hp : M < 4*(ξ^J)^2)
    (h : 256*(ξ^(J-1)*u)^2 ≤ 2*M) : 4*|u| < |ξ| := by
  have he : (4*|ξ^(J-1)*u|)^2 < |ξ^J|^2 := by
    rw [mul_pow, sq_abs, sq_abs]
    linarith only [h, hp, sq_nonneg (ξ^(J-1)*u)]
  have lt : 4*|ξ^(J-1)*u| < |ξ^J| := by
    by_contra! hf
    nlinarith only [he, mul_self_le_mul_self (abs_nonneg _) hf]
  conv_rhs at lt =>
    rw [show ξ^J = ξ^(J-1)*ξ by rw [← pow_succ, show J-1+1=J by omega]]
  rw [abs_mul, abs_mul, mul_left_comm] at lt
  exact lt_of_mul_lt_mul_left lt (abs_nonneg _)

end Squares.Digits
