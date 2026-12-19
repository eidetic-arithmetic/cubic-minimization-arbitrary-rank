import CubicProofBracket
import CubicRankProgram

/-! Integral exponents in a certified box can be read from real variables without adding any operation to the ordered-field language. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {b : A → ℕ} {x y : A → ℝ*}

theorem boundedPower (hy : Expr D A y) (hb : Knows A b)
    (z : A → ℤ) (hz : Expr D A (fun p => (z p : ℝ*)))
    (hs : ∀ p, |(z p : ℝ*)| ≤ (b p : ℝ*)) :
    Expr D A (fun p => y p ^ z p) := by
  have hu := (hz.lt Expr.zero).ite hy.inv hy
  let f (p : A) (i : Fin (b p+1)) : ℝ* :=
    if |(z p : ℝ*)| = (i.val : ℝ*) then
      (if (z p : ℝ*) < 0 then (y p)⁻¹ else y p)^i.val else 0
  have hf : Expr D A (fun p => ∑ i, f p i) := by
    refine Expr.sum hb.succ ?_
    intro B j i hi
    exact ((hz.abs.pull j).eq (Expr.nat hi)).ite ((hu.pull j).pow hi) Expr.zero
  refine hf.congr fun p => ?_
  have ha : ((z p).natAbs : ℝ*) = |(z p : ℝ*)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  have hn : (z p).natAbs ≤ b p := Nat.cast_le (α := ℝ*) |>.mp (ha.trans_le (hs p))
  let k : Fin (b p+1) := ⟨_,Nat.lt_succ_of_le hn⟩
  rw [Finset.sum_eq_single k]
  · unfold f k
    rw [ite_eq_left ha.symm]
    simp only [Int.cast_lt_zero]
    split
    · rename_i h
      rw [inv_pow,← zpow_natCast,Int.ofNat_natAbs_of_nonpos h.le,zpow_neg,inv_inv]
    · rename_i h
      rw [← zpow_natCast,Int.ofNat_natAbs_of_nonneg (le_of_not_gt h)]
  · intro i _ hi
    exact ite_eq_right (fun he => hi (Fin.ext (Nat.cast_injective (R := ℝ*) (he.symm.trans ha.symm))))
  · simp

#print axioms boundedPower
end CubicMin.Machine.Powers
