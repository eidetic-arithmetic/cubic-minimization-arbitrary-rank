import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightDisc

/-! Elementary size calculus in the first cubic order and a lower bound at its real place. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard Real


def Small (x : Trip) (M : ℝ) : Prop :=
  |(x.a:ℝ)| ≤ M ∧ |(x.b:ℝ)| ≤ M ∧ |(x.c:ℝ)| ≤ M

def Bounded (R : Roots) (M t : ℝ) : Prop := ∃ x, atRoot x R.r = t ∧ Small x M

namespace Small

variable {x y : Trip} {M N : ℝ}

theorem pos (h : Small x M) : 0 ≤ M := (abs_nonneg _).trans h.1

theorem mono (h : Small x M) (hl : M ≤ N) : Small x N :=
  ⟨h.1.trans hl,h.2.1.trans hl,h.2.2.trans hl⟩

theorem neg (h : Small x M) : Small ⟨-x.a,-x.b,-x.c⟩ M := by
  simpa only [Small,Int.cast_neg,abs_neg] using h

theorem add (h : Small x M) (k : Small y N) :
    Small ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩ (M+N) := by
  simp only [Small,Int.cast_add]
  exact ⟨(abs_add_le _ _).trans (add_le_add h.1 k.1),
    (abs_add_le _ _).trans (add_le_add h.2.1 k.2.1),
    (abs_add_le _ _).trans (add_le_add h.2.2 k.2.2)⟩

private theorem term {a b : ℝ} (h : |a| ≤ M) (k : |b| ≤ N) : |a*b| ≤ M*N := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

theorem prod (h : Small x M) (k : Small y N) : Small (Trip.prod x y) (5*M*N) := by
  have h0 := mul_nonneg h.pos k.pos
  simp only [Small,Trip.prod]
  push_cast
  have h1 := term h.1 k.1
  have h2 := term h.2.1 k.2.2
  have h3 := term h.2.2 k.2.1
  have h4 := term h.1 k.2.1
  have h5 := term h.2.1 k.1
  have h6 := term h.2.2 k.2.2
  have h7 := term h.1 k.2.2
  have h8 := term h.2.1 k.2.1
  have h9 := term h.2.2 k.1
  simp only [abs_le] at *
  split_ands <;> linarith

theorem eval (R : Roots) (h : Small x M) : |atRoot x R.r| ≤ 5*M := by
  have h1 : |R.r| ≤ 2 := by rw [abs_le]; constructor <;> linarith [R.rlo,R.rhi]
  have h2 : |R.r^2| ≤ 2 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [R.rlo,R.rhi]
  have ha := (abs_add_le _ _).trans (add_le_add h.1 (term h.2.1 h1))
  exact (abs_add_le _ _).trans ((add_le_add ha (term h.2.2 h2)).trans (by linarith))

end Small

end CubicMin.Height
