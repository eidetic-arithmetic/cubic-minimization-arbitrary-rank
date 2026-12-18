import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightLiouville
import Mathlib.Algebra.BigOperators.Fin

/-! Integral nine-coordinate representatives for all grid monomials and their linear combinations. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard Real


abbrev Nine := Fin 3 × Fin 3

def digit (x : Trip) : Fin 3 → ℤ
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c

def tensor (p q : ℕ) (i : Nine) : ℤ :=
  digit (Trip.power p) i.1 * digit (Second.power q) i.2

noncomputable def read (R : Roots) (v : Nine → ℤ) : ℝ :=
  ∑ i : Nine, (v i:ℝ)*(R.r^i.1.val*R.s^i.2.val)

private theorem digit_bound (n : ℕ) (i : Fin 3) :
    |digit (Trip.power n) i| ≤ 2^n ∧ |digit (Second.power n) i| ≤ 2^n := by
  have e : ∀ j : Fin 3,
      |digit (Trip.power n) j| ≤ 2^n ∧ |digit (Second.power n) j| ≤ 2^n := by
    induction n with
    | zero =>
      intro j
      fin_cases j <;> norm_num [digit,Trip.power,Second.power,Trip.one]
    | succ n ih =>
      have h0 := ih 0
      have h1 := ih 1
      have h2 := ih 2
      intro j
      have hp : (0:ℤ) ≤ 2^n := by positivity
      fin_cases j <;>
        norm_num [digit,Trip.power,Trip.step,Second.power,Second.step,abs_le,pow_succ]
          at h0 h1 h2 ⊢ <;> omega
  exact e i

theorem tensor_bound (p q : ℕ) (i : Nine) :
    |tensor p q i| ≤ 2^(p+q) := by
  rw [tensor,abs_mul,pow_add]
  exact mul_le_mul (digit_bound p i.1).1 (digit_bound q i.2).2
    (abs_nonneg _) (by positivity)

theorem read_tensor (R : Roots) (p q : ℕ) :
    read R (tensor p q) = R.r^p*R.s^q := by
  rw [← at_a R p,← at_b R q]
  simp [read,tensor,Fintype.sum_prod_type,Fin.sum_univ_succ,digit,atRoot]
  ring

theorem read_linear {ι : Type} [Fintype ι] (R : Roots) (a : ι → ℤ) (v : ι → Nine → ℤ) :
    read R (fun i => ∑ j, a j*v j i) = ∑ j, (a j:ℝ)*read R (v j) := by
  unfold read
  simp only [Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private def column (v : Nine → ℤ) (j : Fin 3) : Trip :=
  ⟨v (0,j),v (1,j),v (2,j)⟩

theorem read_small {R : Roots} {U : ℝ} (hu : 1 ≤ U) {v : Nine → ℤ}
    (hv : ∀ i, |(v i:ℝ)| ≤ exp U) (he : read R v ≠ 0) :
    exp (-(100*U)) ≤ |read R v| := by
  have hc (j : Fin 3) : Bounded R (exp U) (atRoot (column v j) R.r) :=
    ⟨_,rfl,hv (0,j),hv (1,j),hv (2,j)⟩
  have e : read R v = combine R (atRoot (column v 0) R.r)
      (atRoot (column v 1) R.r) (atRoot (column v 2) R.r) := by
    simp [read,Fintype.sum_prod_type,Fin.sum_univ_succ,combine,column,atRoot]
    ring
  rw [e] at he ⊢
  exact liouville hu (hc 0) (hc 1) (hc 2) he

end CubicMin.Height
