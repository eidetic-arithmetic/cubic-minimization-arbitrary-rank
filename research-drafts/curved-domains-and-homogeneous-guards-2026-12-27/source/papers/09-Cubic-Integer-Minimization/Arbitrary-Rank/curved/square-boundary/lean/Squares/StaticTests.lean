import Squares.StaticPlan

/-! An empty inequality, a hole in a lattice image, and a sloping
cylinder with an infinite kernel. -/

namespace Squares.One.Search.Examples

def axis1 : Price (Fin 1 → ℚ) := LinearMap.proj 0

def cylinder {I : Type} (f : Price (I → ℚ)) (c : ℚ) : Guard I where
  A := f.smulRight f
  b := 0
  c := c
  sym x y := by simp [mul_comm]
  psd x := by simp; exact mul_self_nonneg _

theorem cyl_static {I : Type} (f : Price (I → ℚ)) (c : ℚ) : (cylinder f c).Static :=
  fun _ _ => rfl

def hits {I : Type} [Fintype I] [DecidableEq I] [Encodable I]
    (f : Price (I → ℚ)) (c : ℚ) (bd : Bool) :=
  @decide _ (staticPlan (cylinder f c) (cyl_static f c) bd).inhabited

#guard !hits axis1 1 false
#guard hits axis1 (-1) true
#guard !hits axis1 (-2) true
#guard hits axis1 (-2) false

def axis2 (i : Fin 2) : Price (Fin 2 → ℚ) := LinearMap.proj i
def tilted := axis2 0 - axis2 1

#guard hits tilted 0 true

end Squares.One.Search.Examples
