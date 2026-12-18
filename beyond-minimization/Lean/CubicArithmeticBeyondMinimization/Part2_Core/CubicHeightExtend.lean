import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightSavings
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightEntire
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightInject

/-! Extension by one layer via extrapolation at the distinct integer nodes. -/

set_option autoImplicit false
namespace CubicMin.Height
open Real


private theorem nat_separated {a b : ℕ} (h : (a:ℂ) ≠ b) : 1 ≤ ‖(a:ℂ)-b‖ := by
  have hne : a ≠ b := fun e => h (congrArg Nat.cast e)
  rcases lt_or_gt_of_ne hne with he|he
  · rw [norm_sub_rev]
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [Complex.norm_natCast,Complex.norm_natCast,le_sub_iff_add_le]
    exact_mod_cast (show 1+a ≤ b by omega)
  · apply le_trans _ (norm_sub_norm_le _ _)
    rw [Complex.norm_natCast,Complex.norm_natCast,le_sub_iff_add_le]
    exact_mod_cast (show 1+b ≤ a by omega)

namespace Scale

variable {R : Roots} {m n D K L : ℕ} {X W U Z : ℝ}
variable (S : Scale R m n D K L X W U Z)
include S

theorem extend_grid (c : Coeff K L) (hc : ∀ j, |(c j:ℝ)| ≤ exp W)
    (hzero : ∀ p < D, ∀ q < D, value R m n c p q = 0)
    (p q : ℕ) (hp : p ≤ D) (hq : q ≤ D) : value R m n c p q = 0 := by
  classical
  let f := line R m c
  let x (i : Cell D D) := node m n i.1.val i.2.val
  let A := Finset.univ.image (fun i : Cell D D => (x i:ℂ))
  have hcard : A.card = D^2 := by
    have hi : Function.Injective (fun i : Cell D D => (x i:ℂ)) := by
      intro i j he
      apply S.inject
      exact_mod_cast (show (x i:ℂ) = x j from he)
    unfold A
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ]
    simp [Cell,sq]
  have hin : ∀ w ∈ A, ‖w‖ ≤ ((m:ℝ)+n)*D := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    rw [Complex.norm_natCast]
    exact node_upper m n i.1.isLt.le i.2.isLt.le
  have htiny : ∀ w ∈ A, ‖f w‖ ≤ exp (-Z) := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    have h := S.close_curve c hc i.1.isLt.le i.2.isLt.le
    rw [hzero _ i.1.isLt _ i.2.isLt,zero_sub,abs_neg] at h
    unfold f
    rw [← Complex.ofReal_natCast,line_real,Complex.norm_real,Real.norm_eq_abs]
    exact h
  have hsep : ∀ w ∈ A, ∀ t ∈ A, w ≠ t → 1 ≤ ‖w-t‖ := by
    intro w hw t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact nat_separated
  have h := extrapolate S.rad_pos (exp_pos U).le (exp_pos (-Z)).le f
    (line_entire R m c) (S.outer c hc) A hin htiny hsep (node m n p q)
    (by rw [Complex.norm_natCast]; exact node_upper m n hp hq)
  unfold f at h
  rw [hcard,← Complex.ofReal_natCast,line_real,Complex.norm_real,Real.norm_eq_abs] at h
  by_contra hne
  have hgap := S.arith c hc hp hq hne
  have he := S.close_curve c hc hp hq
  have he' := abs_add_le (value R m n c p q - curve R m c (node m n p q))
    (curve R m c (node m n p q))
  rw [sub_add_cancel] at he'
  linarith [S.saving]

end Scale

end CubicMin.Height
