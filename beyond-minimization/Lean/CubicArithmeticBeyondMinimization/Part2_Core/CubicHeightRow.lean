import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightMonomials
import Mathlib.Algebra.Polynomial.Roots

/-! On at least one of K+1 consecutive abscissae the coefficient polynomial is a nonzero integer. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real Polynomial


variable {K L : ℕ}

def row (c : Coeff K L) (x : ℤ) (l : Fin L) : ℤ :=
  ∑ k : Fin K, c (k,l)*x^k.val

theorem row_exists (c : Coeff K L) (hc : ∃ j, c j ≠ 0) (m A : ℕ) (hm : 0 < m) :
    ∃ p, A ≤ p ∧ p ≤ A+K ∧ ∃ l, row c (↑(m*p)) l ≠ 0 := by
  classical
  obtain ⟨⟨k,l⟩,hk⟩ := hc
  let P := ∑ i : Fin K, C (c (i,l)) * (X:ℤ[X])^i.val
  have hcoeff : P.coeff k.val = c (k,l) := by
    unfold P
    rw [finsetSum_coeff,Finset.sum_eq_single k]
    · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
    · intro i _ hi
      rw [coeff_C_mul_X_pow,ite_eq_right (by intro he; exact hi (Fin.ext he.symm))]
    · simp
  have hne : P ≠ 0 := by
    intro he
    rw [he,coeff_zero] at hcoeff
    exact hk hcoeff.symm
  have hdeg : P.natDegree ≤ K :=
    natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.isLt.le)
  let f (i : Fin (K+1)) : ℤ := ↑(m*(A+i.val))
  have hf : Function.Injective f := by
    intro i j h
    unfold f at h
    have e : m*(A+i.val) = m*(A+j.val) := by exact_mod_cast h
    exact Fin.ext (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hm e))
  have hcard : (Finset.univ.image f).card = K+1 := by
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
  by_contra! hzero
  have hsub : Finset.univ.image f ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset,mem_roots hne]
    change eval _ P = 0
    have e := hzero (A+i.val) (by omega) (by omega) l
    simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    exact e
  have hle := (Finset.card_le_card hsub).trans
    (P.roots.toFinset_card_le.trans (card_roots' P))
  omega

theorem value_row (R : Roots) (m n : ℕ) (c : Coeff K L) (p : ℕ) :
    value R m n c p 0 = ∑ l : Fin L, (row c (↑(m*p)) l:ℝ)*(R.r^p)^l.val := by
  rw [value,Fintype.sum_prod_type_right]
  simp only [node,Nat.mul_zero,Nat.add_zero,Nat.zero_mul,pow_zero,mul_one,row,Int.cast_sum,
    Int.cast_mul,Int.cast_natCast,Int.cast_pow,Finset.sum_mul,pow_mul]

theorem row_sum (c : Coeff K L) {x : ℕ} {W B : ℝ} (hb : 0 ≤ B)
    (hc : ∀ i, |(c i:ℝ)| ≤ exp W) (hx : (x:ℝ) ≤ exp B)
    (hn : (Fintype.card (Cell K L):ℝ) ≤ exp W) :
    (∑ l, |(row c x l:ℝ)|) ≤ exp (2*W + K*B) := by
  calc
    _ ≤ ∑ _j : Cell K L, exp W*exp (K*B) := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_le_sum fun l _ => ?_
      simp only [row,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (x:ℝ)^i.val)]
      have hi : (i.val:ℝ) ≤ K := by exact_mod_cast i.isLt.le
      exact mul_le_mul (hc _) ((pow_exp (by positivity) hx _).trans
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi hb))) (by positivity) (by positivity)
    _ ≤ exp W*(exp W*exp (K*B)) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring

end CubicMin.Height
