import CubicExplicitChange
import CubicExplicitHeights
import CubicExplicitPlaces

/-! A single elementary budget for both alternatives of the explicit Subspace Theorem. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {ι κ : Type} [Fintype ι] [Fintype κ]


open EffectiveSubspace.Arithmetic.Roth.Subspace

def big (b : ℕ) := 2 ^ ((16 * (b + b + 1)) ^ (3*b + 70) *
    ((b + 1)^7 * (b + 1)^6 * ((b+1)*(b+1)+1)^7))

def cut (b : ℕ) := b * ((big b + 4^b * (b+1)^2) * (1+b+b+b))

theorem big_enough {r R d t b : ℕ} (hr : r ≤ b) (hR : R ≤ b) (hd : d ≤ b) (ht : t ≤ b) :
    singleBound r R d t ≤ big b := by
  unfold singleBound big
  have hh := (Nat.log_le_self 2 ((d+1)*(t+1))).trans
    (Nat.mul_le_mul (Nat.succ_le_succ hd) (Nat.succ_le_succ ht))
  gcongr; omega

structure Data (K : Type) [Field K] [NumberField K] (b : ℕ) : Prop where
  deg : finrank ℚ K ≤ b
  disc : Real.log |(discr K : ℝ)| ≤ b

theorem Data.mono {b c : ℕ} (h : Data K b) (hc : b ≤ c) : Data K c :=
  ⟨h.deg.trans hc,h.disc.trans (by exact_mod_cast hc)⟩

theorem Data.cast {b : ℕ} (h : Data K b) : (finrank ℚ K : ℝ) ≤ b := by exact_mod_cast h.deg

theorem cut_est {b n r R : ℕ} (h : Data K b) (hn : n ≤ b) (hr : r ≤ b) (hR : R ≤ b)
    {B P : ℝ} (hb : B ≤ b) (hp : P ≤ b) :
    (finrank ℚ K : ℝ) * (singleBound r R (finrank ℚ K) n *
      (1 + B + Real.log |(discr K : ℝ)| + P)) ≤ cut b ∧
    (finrank ℚ K : ℝ) * (4 ^ r * (r + 1) ^ 2 * (1 + B)) ≤ cut b := by
  have h1 := h.cast
  have h2 := h.disc
  have h3 : (singleBound r R (finrank ℚ K) n : ℝ) ≤ big b := by
    exact_mod_cast big_enough hr hR h.deg hn
  unfold cut
  push_cast
  constructor
  · have h4 := h3.trans (le_add_of_nonneg_right
      (by positivity : 0 ≤ (4:ℝ)^b * (b + 1)^2))
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith only [hb,hp,h2] : 1+B+Real.log |(discr K : ℝ)| + P ≤ 1+(b:ℝ)+b+b)
      (Nat.cast_nonneg (singleBound r R (finrank ℚ K) n))) (Nat.cast_nonneg _)).trans
    exact mul_le_mul h1 (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity) (Nat.cast_nonneg _)
  · have h4 : ((4:ℝ)^r * (r + 1)^2) ≤ (big b:ℝ) + (4:ℝ)^b * (b + 1)^2 := by
      apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hr)
        (pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr hr) 1) _)
        (by positivity) (by positivity)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith only [hb,Nat.cast_nonneg (α := ℝ) b] : 1+B ≤ 1+(b:ℝ)+b+b) (by positivity : 0 ≤ (4:ℝ)^r*((r:ℝ)+1)^2))
      (Nat.cast_nonneg _)).trans
    exact mul_le_mul h1 (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity) (Nat.cast_nonneg _)

#print axioms cut_est
end CubicMin.Explicit
