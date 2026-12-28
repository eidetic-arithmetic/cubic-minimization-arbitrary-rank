import Squares.Easy

/-!
The same rational quadratic can be hard for the inequality and have an
empty equality domain. A second positive coefficient, however small,
must not be rounded away.
-/

namespace Squares.One.Search.Examples
open Guard

def coord (i : Fin 3) : Price (Fin 3 → ℚ) := LinearMap.proj i

def testGuard (a b d c : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Guard (Fin 3) where
  A := a • (coord 0).smulRight (coord 0) + b • (coord 1).smulRight (coord 1)
  b := (-d) • coord 2
  c := c
  sym u v := by simp [coord]; ring
  psd v := by
    simp [coord]
    nlinarith only [mul_nonneg ha (sq_nonneg (v 0)),mul_nonneg hb (sq_nonneg (v 1))]

def parityGuard := testGuard 2 2 2 1 (by decide) (by decide)
def thinGuard := testGuard 1 0 1 0 (by decide) (by decide)
def smallGuard := testGuard 1 (1/37) 1 0 (by decide) (by norm_num)
def staticGuard := testGuard 1 1 0 (-1) (by decide) (by decide)

#guard decidableSide thinGuard false
#guard decidableSide thinGuard true
#guard !decidableSide smallGuard true
#guard !decidableSide parityGuard false
#guard decidableSide parityGuard true
#guard decidableSide staticGuard false
#guard decidableSide staticGuard true

end Squares.One.Search.Examples
