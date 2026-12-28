import Squares.Rounding

/-!
Height normalization before any inequalities. At one fixed abscissa the two
blocks have arbitrary finite sizes. A single translation in the constant block
kills the uncontrolled term linear in U in the normalized difference.
-/
noncomputable section
namespace Squares.One
variable {I K R : Type} [Field R]

def times (t : R) (x : I → R) : I → R := fun i => t*x i
def shift (t : R) (x y : I → R) : I → R := fun i => t*x i - y i

variable [Fintype I] [Fintype K]

theorem bil_shift (H : I → K → R) (v p : I → R) (w q : K → R) (t : R) :
    bil H (shift t v p) (shift t w q) =
      t^2 * bil H v w - t * (bil H v q + bil H p w) + bil H p q := by
  simp only [shift, bil, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bil_times (H : I → K → R) (v : I → R) (w : K → R) (t : R) :
    bil H (times t v) (times t w) = t^2 * bil H v w := by
  simp only [times, bil, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bil_cross (H : I → K → R) (v : I → R) (w q : K → R) (t : R) :
    bil H (times t v) (shift t w q) = t^2 * bil H v w - t * bil H v q := by
  simp only [times, shift, bil, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem lin_times (b x : I → R) (t : R) : lin b (times t x) = t * lin b x := by
  simp only [times, lin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem lin_shift (b x y : I → R) (t : R) : lin b (shift t x y) = t * lin b x - lin b y := by
  simp only [shift, lin, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- 'D' has w indices first and u indices second. -/
structure Normal (I K R : Type) where
  a : R
  b : R
  q : R
  c : R
  A : I → I → R
  B : I → I → R
  C : K → K → R
  D : I → K → R
  l : I → R
  r : I → R
  l' : K → R
  r' : K → R

namespace Normal
variable (F : Normal I K R)

def value (t : R) (w : I → R) (u : K → R) :=
  F.a*t^3 + F.b*t^2 + F.q*t + F.c +
  2*(t*lin F.l w + lin F.r w + t*lin F.l' u + lin F.r' u) +
  t*bil F.A w w + bil F.B w w + 2*bil F.D w u + bil F.C u u

/-- For symmetric C this is C z = r'. -/
def Centers (z : K → R) :=
  ∀ u, bil F.C u z + bil F.C z u = 2*lin F.r' u

def adjustedQ (z : K → R) := F.q - 2 * lin F.l' z
def adjustedC (z : K → R) := F.c - bil F.C z z
def adjustedR (z : K → R) (v : I → R) := lin F.r v - bil F.D v z

/-- For symmetric A this is A p = r - D z. -/
def Solves (z : K → R) (p : I → R) :=
  ∀ v, bil F.A v p + bil F.A p v = 2*F.adjustedR z v

def middle (v : I → R) (u : K → R) :=
  F.b + 2*lin F.l v + 2*lin F.l' u + bil F.B v v + 2*bil F.D v u + bil F.C u u

variable {F} {z : K → R}

theorem normalize (hz : F.Centers z) (v : I → R) (u : K → R) (t : R) :
    F.value t (times t v) (shift t u z) =
      (F.a+bil F.A v v)*t^3 + F.middle v u*t^2 +
        (F.adjustedQ z + 2*F.adjustedR z v)*t + F.adjustedC z := by
  simp only [value, lin_times, lin_shift, bil_times, bil_cross, bil_shift,
    middle, adjustedQ, adjustedR, adjustedC, hz u]
  linear_combination hz z

theorem compare (hz : F.Centers z) (v : I → R) (u : K → R) (s t : R) :
    s^2 * F.value t (times t v) (shift t u z) -
      t^2 * F.value s (times s v) (shift s u z) =
    (t-s) * ((F.a+bil F.A v v)*s^2*t^2 -
        (F.adjustedQ z + 2*F.adjustedR z v)*s*t - (s+t)*F.adjustedC z) := by
  rw [normalize hz, normalize hz]
  ring

theorem complete {p : I → R} (hp : F.Solves z p) (v : I → R) (s t : R) :
    bil F.A v v*s^2*t^2 - 2*F.adjustedR z v*s*t =
      bil F.A (shift (s*t) v p) (shift (s*t) v p) - bil F.A p p := by
  rw [bil_shift, hp v]
  ring

end Normal
end Squares.One
