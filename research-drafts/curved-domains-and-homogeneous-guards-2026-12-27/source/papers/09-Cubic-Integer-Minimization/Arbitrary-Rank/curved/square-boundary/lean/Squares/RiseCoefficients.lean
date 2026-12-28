import Squares.MarginSound

/-! After rescaling, the unknown coefficient of t² cancels. The three
remaining power coefficients suffice for the forward-difference test. -/

namespace Squares.One.Search
open Pencil

theorem cubic_ready {f : ℤ → ℤ} {a b c : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (e : ∀ i : ℤ, (f i:ℚ) = a*(i:ℚ)^3 + b*(i:ℚ)^2 + c*i) : Ready 0 f := by
  refine ⟨?_,?_,?_⟩ <;> apply Int.cast_le (R := ℚ) |>.mp <;>
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,e,Int.cast_zero,
      Int.cast_one,Int.cast_ofNat] <;> linarith only [ha,hb,hc]

def series (α β γ δ t : ℚ) := α*t^3+β*t^2+γ*t+δ

theorem difference_ready {f : ℤ → ℤ} {α β γ δ s M : ℚ}
    (e : ∀ i : ℤ, (f i:ℚ) = 2*(s^2*series α β γ δ (s+i) -
      (s+i:ℚ)^2*(series α β γ δ s + i*M))) (hs : 0 < s)
    (hr : 0 ≤ α*s^2-M) (bound : γ*s^2+2*|δ| * s ≤ (α*s^2-M)*s^2) : Ready 0 f := by
  let r := α*s^2-M
  have hd := mul_le_mul_of_nonneg_right (le_abs_self δ) hs.le
  have c : 0 ≤ 2*(r*s^2-γ*s^2-2*δ*s) := by
    unfold r
    linarith only [bound,hd]
  have b : 0 ≤ 2*(2*r*s-γ*s-δ) := by
    apply nonneg_of_mul_nonneg_left _ hs
    unfold r
    linarith only [bound,hd,mul_nonneg hr (sq_nonneg s),mul_nonneg (abs_nonneg δ) hs.le]
  apply cubic_ready (show 0 ≤ 2*r from mul_nonneg (by decide) hr) b c
  intro i
  rw [e]
  unfold r series
  ring

section Estimate
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {P : Pencil V} {z p : V} {x : ℤ} {s M : ℚ}

def first (P : Pencil V) (b : ℚ) (w : V) := b^2*P.a + P.A w w
def third (P : Pencil V) (x : ℤ) (b : ℚ) (w z p : V) :=
  b^2*P.adjQ x z + 2*b*P.A p w

theorem powers (pos : Form.Nonneg P.A) (ha : 0 < P.a)
    (small : P.Small x z p s) (hm : M ≤ P.a/2*s^2) (b : ℚ) (w : V) :
    0 ≤ first P b w*s^2-b^2*M ∧
    third P x b w z p*s^2 + 2*|b^2*P.adjC x z| * s ≤ (first P b w*s^2-b^2*M)*s^2 := by
  have m := mul_le_mul_of_nonneg_left hm (sq_nonneg b)
  constructor
  · unfold first
    linarith only [m,mul_nonneg (pos w) (sq_nonneg s),
      mul_nonneg (sq_nonneg b) (mul_nonneg ha.le (sq_nonneg s))]
  have sq := pos ((s^2) • w - b • p)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    P.sa w p] at sq
  unfold first third
  rw [abs_mul,abs_of_nonneg (sq_nonneg b)]
  have adj := mul_le_mul_of_nonneg_right (le_abs_self (P.adjQ x z)) (sq_nonneg s)
  unfold Pencil.Small at small
  linarith only [sq,mul_le_mul_of_nonneg_right m (sq_nonneg s),
    mul_le_mul_of_nonneg_left adj (sq_nonneg b),mul_le_mul_of_nonneg_left small (sq_nonneg b)]

end Estimate
end Squares.One.Search
