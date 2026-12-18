import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightNine
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightSiegel

/-! The grid matrix, its auxiliary kernel polynomial, and arithmetic separation of evaluations. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real


abbrev Coeff (K L : ℕ) := Fin K × Fin L → ℤ
abbrev Cell (K L : ℕ) := Fin K × Fin L

variable {K L : ℕ}

def node (m n p q : ℕ) : ℕ := m*p+n*q

def entry (m n p q : ℕ) (i : Nine) (j : Cell K L) : ℤ :=
  ((node m n p q):ℤ)^j.1.val * tensor (p*j.2.val) (q*j.2.val) i

noncomputable def value (R : Roots) (m n : ℕ) (c : Coeff K L) (p q : ℕ) : ℝ :=
  ∑ j : Cell K L, (c j:ℝ) * (node m n p q:ℝ)^j.1.val *
       (R.r^(p*j.2.val) * R.s^(q*j.2.val))

theorem value_encoded (R : Roots) (m n : ℕ) (c : Coeff K L) (p q : ℕ) :
    value R m n c p q =
    read R (fun i => ∑ j : Cell K L, c j*entry m n p q i j) := by
  simp only [entry,← mul_assoc]
  rw [read_linear R (fun j : Cell K L => c j*(node m n p q:ℤ)^j.1.val)
    (fun j => tensor (p*j.2.val) (q*j.2.val))]
  simp only [read_tensor,Int.cast_mul,Int.cast_pow,Int.cast_natCast,value]

theorem value_gap {R : Roots} (m n : ℕ) (c : Coeff K L) {p q : ℕ} {U B W : ℝ}
    (hu : 1 ≤ U) (hn : (Fintype.card (Cell K L):ℝ) ≤ exp B)
    (hc : ∀ j, |(c j:ℝ)| ≤ exp W)
    {T : ℝ} (he : ∀ i (j : Cell K L), |(entry m n p q i j:ℝ)| ≤ exp T)
    (hs : B+W+T ≤ U) (hx : value R m n c p q ≠ 0) :
    exp (-(100*U)) ≤ |value R m n c p q| := by
  rw [value_encoded] at hx ⊢
  refine read_small hu (fun i => ?_) hx
  simp only [Int.cast_sum,Int.cast_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _j : Cell K L, exp W * exp T := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hc j) (he i j) (abs_nonneg _) (exp_pos _).le
    _ ≤ exp B * (exp W * exp T) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hn (by positivity)
    _ ≤ exp U := by rw [←mul_assoc,←exp_add,←exp_add]; exact exp_le_exp.mpr hs

theorem aux_poly (R : Roots) (m n D : ℕ) {W : ℝ} (hw : 1 ≤ W)
    (hn : (Fintype.card (Cell K L):ℝ) ≤ exp W)
    (hc : 5*Fintype.card (Cell D D × Nine) < Fintype.card (Cell K L))
    (he : ∀ p < D, ∀ q < D, ∀ i (j : Cell K L), |(entry m n p q i j:ℝ)| ≤ exp W) :
    ∃ c : Coeff K L, (∃ i, c i ≠ 0) ∧ (∀ j, |(c j:ℝ)| ≤ exp W) ∧
      ∀ p < D, ∀ q < D, value R m n c p q = 0 := by
  let A (x : Cell D D × Nine) (j : Cell K L) :=
    entry m n x.1.1.val x.1.2.val x.2 j
  obtain ⟨c,hc₀,hb,hz⟩ :=
    small_kernel A hw hn (fun x j => he _ x.1.1.isLt _ x.1.2.isLt x.2 j) hc
  refine ⟨c,hc₀,hb,fun p hp q hq => ?_⟩
  rw [value_encoded]
  have v (i : Nine) : ∑ j, c j*entry m n p q i j = 0 :=
    hz ((⟨p,hp⟩,⟨q,hq⟩),i)
  simp [read,v]

end CubicMin.Height
