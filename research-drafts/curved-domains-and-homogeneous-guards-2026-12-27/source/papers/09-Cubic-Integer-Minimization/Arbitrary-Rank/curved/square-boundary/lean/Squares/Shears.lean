import Squares.HeightIdentity
import Squares.Vertical

/-!
Algebra of both shears. Write D with its w index first, as in HeightIdentity.
The first shear is applied to the original objective, which need not have
zero coefficient of t² w. The second uses a zero *adjusted* cubic coefficient.
-/
noncomputable section
namespace Squares.One
variable {I K R : Type} [Field R] [Fintype I] [Fintype K]

def down (x p : I → R) (t : R) := fun i => x i - t*p i

theorem bil_down (H : I → I → R) (x p : I → R) (t : R) :
    bil H (down x p t) (down x p t) =
      bil H x x - t * (bil H p x + bil H x p) + t^2 * bil H p p := by
  simp only [down, bil, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cross_down (H : I → K → R) (x p : I → R) (u : K → R) (t : R) :
    bil H (down x p t) u = bil H x u - t * bil H p u := by
  simp only [down, bil, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem down_cross (H : I → K → R) (x : I → R) (u p : K → R) (t : R) :
    bil H x (down u p t) = bil H x u - t * bil H x p := by
  simp only [down, bil, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem lin_down (l x p : I → R) (t : R) : lin l (down x p t) = lin l x - t * lin l p := by
  simp only [down, lin, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

namespace Normal
variable (F : Normal I K R)

def input (d : I → R) (t : R) (w : I → R) (u : K → R) :=
  F.value t w u + 2*t^2*lin d w

def shear (p l : I → R) (l' : K → R) : Normal I K R :=
  { F with
    a := F.a - bil F.A p p
    b := F.b + bil F.B p p - 2*lin F.l p
    q := F.q - 2*lin F.r p
    l := l
    l' := l' }

/-- p solves A p = d, l and l' absorb B p and the transpose of D times p. -/
theorem first_shear (p d l : I → R) (l' : K → R)
    (hA : ∀ w, bil F.A p w + bil F.A w p = 2 * lin d w)
    (hB : ∀ w, bil F.B p w + bil F.B w p = 2 * (lin F.l w - lin l w))
    (hD : ∀ u, bil F.D p u = lin F.l' u - lin l' u) (t : R) (w : I → R) (u : K → R) :
    F.input d t (down w p t) u = (F.shear p l l').value t w u := by
  simp only [input,value,shear,lin_down,bil_down,cross_down F.D,hA w,hB w,hD u]
  linear_combination t^3 * hA p

def lowerB (z : K → R) := F.b - bil F.C z z
def slope (z : K → R) (p w : I → R) :=
  bil F.A w w + F.q - 2*lin F.r' z - bil F.A p p

/-- z solves C z = ℓ' and p solves A p = ℓ - D z. -/
structure VerticalShift (z : K → R) (p : I → R) : Prop where
  zero : F.a = 0
  C : ∀ u, bil F.C z u + bil F.C u z = 2*lin F.l' u
  A : ∀ w, bil F.A p w + bil F.A w p = 2*(lin F.l w - bil F.D w z)

variable {F} {z : K → R} {p : I → R}

theorem second_shear (h : F.VerticalShift z p) (t : R) (w : I → R) (u : K → R) :
    F.value t (down w p 1) (down u z t) =
      F.lowerB z*t^2 + F.slope z p w*t + F.value 0 (down w p 1) u := by
  simp only [value,lowerB,slope,h.zero,lin_down,bil_down,down_cross F.D,cross_down F.D,h.C u,h.A w]
  linear_combination t^2 * h.C z + t * h.A p

theorem period_law (h : F.VerticalShift z p) (t P k : R) (w : I → R) (u : K → R) :
    F.value (t+P*k) (down w p 1) (down u z (t+P*k)) =
      F.value t (down w p 1) (down u z t) +
      P*(2*F.lowerB z*t + F.slope z p w)*k + (P^2*F.lowerB z)*k^2 := by
  rw [second_shear h, second_shear h]
  ring

end Normal

/-- An affine coefficient minus a positive square cannot stay nonnegative
on all integers unless its quadratic and linear coefficients vanish. -/
theorem downward {a b c : ℤ} (ha : 0 ≤ a)
    (ok : ∀ i : ℤ, 0 ≤ -a*i^2 + b*i + c) : a = 0 ∧ b = 0 := by
  let n := |c|+1
  have hn : 1 ≤ n := by have := abs_nonneg c; dsimp [n]; omega
  have hc : c < n := by have := le_abs_self c; dsimp [n]; omega
  have right := ok n
  have left := ok (-n)
  have a0 : a = 0 := by
    by_contra bad
    have hle := le_mul_of_one_le_left (sq_nonneg n) (show 1 ≤ a by omega)
    nlinarith only [right,left,hle,hc,hn]
  rw [a0] at right left
  refine ⟨a0, ?_⟩
  rcases lt_trichotomy b 0 with h|h|h
  · have := mul_le_mul_of_nonneg_right (show b ≤ -1 by omega) (show 0 ≤ n by omega)
    linarith only [this,hc,right]
  · exact h
  · have := le_mul_of_one_le_left (show 0 ≤ n by omega) (show 1 ≤ b by omega)
    linarith only [this,hc,left]

end Squares.One
