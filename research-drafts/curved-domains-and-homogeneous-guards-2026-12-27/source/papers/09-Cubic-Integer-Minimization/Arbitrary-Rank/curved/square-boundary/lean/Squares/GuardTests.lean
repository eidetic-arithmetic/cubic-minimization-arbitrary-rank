import Squares.GuardPlan
import Squares.StaticTests
import Squares.EasyTests

/-! End-to-end calculations, starting only with the coefficients. -/

namespace Squares.One.Search.Examples
open Cost

def edge (d c : ℚ) : Guard (Fin 1) where
  A := 0
  b := (-d) • axis1
  c := c
  sym _ _ := rfl
  psd _ := le_rfl

def coordCost : Cost (Fin 1) := monom 1 [0] (by decide)

def solveLine (Q : Guard (Fin 1)) (bd : Bool) (F : Cost (Fin 1)) :=
  match prepare Q bd with
  | .universal _ => none
  | .algorithm h P =>
    match (guardMethod Q bd h P F).optimize P.inhabited with
    | .empty _ => some none
    | .answer (.minimum m z _ _ _) => some (some (m,z 0))
    | .answer (.unbounded ..) => none

#guard solveLine (edge 3 (-5)) false coordCost == some (some (-1,-1))
#guard solveLine (edge 3 (-5)) true coordCost == some none
#guard solveLine (edge (-3) (-6)) true coordCost == some (some (2,2))
#guard solveLine (cylinder axis1 (-1)) true coordCost == some (some (-1,-1))

#guard match prepare parityGuard true with
  | .algorithm _ P => !@decide _ P.inhabited
  | _ => false

#guard match prepare parityGuard false with
  | .universal _ => true
  | _ => false

def slant (c : ℚ) : Guard (Fin 2) where
  A := tilted.smulRight tilted
  b := (-1:ℚ) • axis2 1
  c := c
  sym x y := by simp [mul_comm]
  psd x := by simp; exact mul_self_nonneg _

def pay : Cost (Fin 2) := monom 1 [1] (by decide)

#guard match prepare (slant 0) false with
  | .algorithm h P =>
    match (guardMethod _ _ h P pay).optimize P.inhabited with
    | .answer (.minimum m z _ _ _) => m == 0 && z 0 == 0 && z 1 == 0
    | _ => false
  | _ => false

#guard match prepare (slant 1) true with
  | .algorithm h P =>
    match (guardMethod _ _ h P pay).optimize P.inhabited with
    | .answer (.minimum m z _ _ _) => m == 1 && z 0 == 1 && z 1 == 1
    | _ => false
  | _ => false

#guard match prepare (slant 0) false with
  | .algorithm h P => @decide _ (guardMethod _ _ h P pay).coercive
  | _ => false

#guard match prepare (edge (-2) 0) false with
  | .algorithm h P =>
    match (guardMethod _ _ h P coordCost).optimize P.inhabited with
    | .answer (.unbounded v _) => v 0 9 < v 0 0
    | _ => false
  | _ => false

end Squares.One.Search.Examples
