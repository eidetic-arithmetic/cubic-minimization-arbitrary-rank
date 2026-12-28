import Squares.Orders

/-!
All that the height argument uses about the bottom polynomial is an
eventual positive quadratic lower bound. It also permits higher even degrees.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Set

theorem top_sign {f : ℤ → ℚ} {n k : ℕ} {a : ℚ} (h : PolySeq n f) (hk : n < k)
    (ok : ∀ᶠ x : ℤ in atTop, 0 ≤ a * (x : ℚ)^k + f x) : 0 ≤ a := by
  by_contra! hn
  have ev := (h.dominated hk (neg_pos.mpr hn)).filter_mono atTop_le_cofinite
  obtain ⟨x,hx,hp,he⟩ := (ev.and ((eventually_ge_atTop 0).and ok)).exists
  rw [abs_of_nonneg (show 0 ≤ (x : ℚ) by exact_mod_cast hp)] at hx
  linarith only [hx,le_abs_self (f x),he]

theorem affine_nonneg {b c : ℚ} (ok : ∀ x : ℤ, 0 ≤ b*(x : ℚ) + c) : b = 0 := by
  have h : 0 ≤ b := top_sign (PolySeq.const (n := 0) c) (k := 1) (by decide)
    (Eventually.of_forall fun x => by simpa using ok x)
  have k : 0 ≤ -b := top_sign (PolySeq.const (n := 0) c) (k := 1) (by decide)
    (Eventually.of_forall fun x => by simpa using ok (-x))
  linarith

theorem second_sign {a b c : ℚ} (ok : ∀ᶠ x : ℤ in atTop,
    0 ≤ a*(x : ℚ)^2 + b*x + c) : 0 ≤ a := by
  apply top_sign (PolySeq.affine c b) (k := 2) (by decide)
  filter_upwards [ok] with x hx
  rw [smul_eq_mul]
  linarith only [hx]

theorem third_sign {a b c d : ℚ} (ok : ∀ᶠ x : ℤ in atTop,
    0 ≤ a*(x : ℚ)^3 + b*(x : ℚ)^2 + c*x + d) : 0 ≤ a := by
  apply top_sign (PolySeq.quadratic d c b) (k := 3) (by decide)
  filter_upwards [ok] with x hx
  simp only [smul_eq_mul]
  linarith only [hx]

def Tall (s : ℤ[X]) : Prop :=
  ∃ c : ℚ, 0 < c ∧ ∀ᶠ x : ℤ in cofinite, c * |(x : ℚ)|^2 ≤ ((eval x s : ℤ) : ℚ)

namespace Tall
variable {s : ℤ[X]}

theorem quadratic {a : ℤ} (ha : 0 < a) (b c : ℤ) :
    Tall (C a * X^2 + C b * X + C c) := by
  have h : (0 : ℚ) < a := by exact_mod_cast ha
  refine ⟨(a : ℚ)/2,by positivity,?_⟩
  filter_upwards [(PolySeq.affine (c : ℚ) (b : ℚ)).dominated (m := 2) (by decide)
    (half_pos h)] with x hx
  simp only [smul_eq_mul,sq_abs,eval_add,eval_mul,eval_pow,eval_X,eval_C,Int.cast_add,
    Int.cast_mul,Int.cast_pow] at *
  linarith only [(abs_lt.mp hx).1]

theorem positive (h : Tall s) : ∀ᶠ x : ℤ in cofinite, 0 < ((eval x s : ℤ) : ℚ) := by
  obtain ⟨c,hc,hs⟩ := h
  filter_upwards [hs,PolySeq.large 0] with x hx hp
  exact lt_of_lt_of_le (by positivity) hx

theorem dominates (h : Tall s) {f : ℤ → ℚ} {n k : ℕ} (hf : PolySeq n f)
    (lt : n < 2*k) {ε : ℚ} (he : 0 < ε) :
    ∀ᶠ x : ℤ in cofinite, |f x| < ε * ((eval x s : ℤ) : ℚ)^k := by
  obtain ⟨c,hc,hs⟩ := h
  have ev := hf.dominated lt (mul_pos he (pow_pos hc k))
  filter_upwards [hs,ev] with x hx hv
  rw [pow_mul,mul_assoc,← mul_pow] at hv
  exact hv.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) he.le)

theorem term (h : Tall s) {f : ℤ → ℚ} {n k : ℕ} (hf : PolySeq n f)
    (lt : n < 2*k) {ε : ℚ} (he : 0 < ε) :
    ∀ᶠ x : ℤ in cofinite, f x < ε * ((eval x s : ℤ) : ℚ)^k :=
  (h.dominates hf lt he).mono (fun _ hv => lt_of_le_of_lt (le_abs_self _) hv)

theorem grows (h : Tall s) (K : ℚ) : ∀ᶠ x : ℤ in cofinite, K < ((eval x s : ℤ) : ℚ) := by
  simpa only [one_mul,pow_one] using h.term (PolySeq.const (n := 0) K)
    (k := 1) (by decide) zero_lt_one

end Tall
end Squares.One
