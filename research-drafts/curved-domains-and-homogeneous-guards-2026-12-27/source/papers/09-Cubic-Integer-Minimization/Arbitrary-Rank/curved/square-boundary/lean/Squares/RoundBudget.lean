import Squares.GapDegree

/-! One plus twice the trace pays for rounding and leaves at least
one unit per increased height. No positive spectral gap is needed. -/

namespace Squares.One.Search
open Polynomial Pencil Sheet
variable {I : Type} [Fintype I] [DecidableEq I] {P : Pencil (I → ℚ)}
  {d : Price (I → ℚ)} {F : Sheet I} {s : ℤ[X]} (g : P.Grid F d 0)
  (h : ∀ a ∈ Sheet.graph s, ∀ v, 0 ≤ F.val a v)
include g h

theorem budget_round (x r : ℤ) (hr : 1 ≤ r) (v : I → ℚ) :
    let y := eval x s
    ∃ w, (F.val (x,y) w : ℚ) + r ≤ P.raw d x y v + (r:ℚ)*reserve F x y := by
  let y := eval x s
  obtain ⟨m,hm⟩ := g.lower (R := Sheet.graph s) ⟨0,h⟩
  have pos := (Form.of_lower (H := P.H x y) (l := P.price d x y)
    (c := P.scalar x y + P.margin x y - m) (by
      intro u
      have lo := hm x y rfl u
      unfold raw at lo
      linarith only [lo])).1
  have diag (i : I) : 0 ≤ P.H x y (delta i) (delta i) := pos _
  have margin : 0 ≤ P.margin x y := by
    rw [← P.sum_diag]
    exact div_nonneg (Finset.sum_nonneg fun i _ => diag i) (by decide)
  obtain ⟨w,hw⟩ := round_quarter (P.axis d x y) diag 0 v
  change P.raw d x y (0 + castGrid w) ≤ _ at hw
  rw [P.sum_diag,← show (y:ℚ) • (0 : I → ℚ) = 0 from smul_zero _,g] at hw
  have hr' : (1:ℚ) ≤ r := by exact_mod_cast hr
  refine ⟨w,?_⟩
  rw [reserve_eq g]
  change (F.val (x,y) w : ℚ) + r ≤ P.raw d x y v + (r:ℚ)*(1 + 8*P.margin x y)
  linarith only [hw,margin,mul_le_mul_of_nonneg_right hr' margin]

theorem pay_height (x t : ℤ) (hy : 0 < eval x s) (ht : eval x s < t)
    (v : I → ℤ) (z : I → ℚ)
    (e : let y := eval x s
         (t:ℚ)^2*(P.raw d x y z + (t-(y:ℚ))*reserve F x y) ≤ (y:ℚ)^2*F.val (x,t) v) :
    ∃ w, F.val (x,eval x s) w + (t-eval x s) ≤ F.val (x,t) v := by
  let y := eval x s
  have ge : y+1 ≤ t := by dsimp [y]; omega
  obtain ⟨w,hw⟩ := budget_round g h x (t-y) (by omega) z
  rw [Int.cast_sub] at hw
  have a : 0 ≤ (F.val (x,y) w : ℚ) := by exact_mod_cast h (x,y) rfl w
  have hp : 0 < (y:ℚ) := Int.cast_pos.mpr hy
  have hl : (y:ℚ) ≤ t := Int.cast_le.mpr ht.le
  refine ⟨w,?_⟩
  apply Int.cast_le (R := ℚ) |>.mp
  rw [Int.cast_add,Int.cast_sub]
  apply (mul_le_mul_iff_right₀ (pow_pos hp 2)).mp
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hl 2)
    (add_nonneg a (sub_nonneg.mpr hl))).trans
    ((mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans e)

end Squares.One.Search
