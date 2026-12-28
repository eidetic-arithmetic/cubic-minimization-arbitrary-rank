import Squares.SquarePlan
import Squares.AffinePlan
import Squares.Easy

/-! Compute a plan for every guard on the algorithmic side of the
classification, including empty domains of high rank with drift. -/

namespace Squares.One.Search
open Set Curve
variable {I : Type} [Fintype I] [DecidableEq I] (Q : Guard I) (bd : Bool)

def noForm : Decidable (∀ z, Q.image z = 0) :=
  decidable_of_iff (∀ i j, Q.A (unitQ i) (unitQ j) = 0) (by
    constructor
    · intro h z
      apply prices_equal
      intro j
      change Q.A (castGrid z) (unitQ j) = 0
      rw [span_read Q (castGrid z)]
      simp [h]
    intro h i j
    have e : Q.A (castGrid (unitZ i)) = 0 := h _
    rw [unit_cast] at e
    rw [e,LinearMap.zero_apply])

def guardPlan [Encodable I] (h : Q.Easy bd) : Plan (Q.region bd) :=
  let _ := stationary Q
  if e : Q.Static then staticPlan Q e bd
  else
    let _ := lowRank Q
    if r : Module.finrank ℚ Q.A.range ≤ 1 then
      let _ := noForm Q
      if z : ∀ x, Q.image x = 0 then Half.guard Q e z bd
      else Parabolic.guard Q e z r bd
    else (Plan.empty I).congr ((h.resolve_right (not_or.mpr ⟨e,r⟩)).symm)

def guardMethod (h : Q.Easy bd) (P : Plan (Q.region bd)) (F : Cost I) :
    Method (Q.region bd) F where
  structural := by
    obtain ⟨f,hf,eq⟩ := F.valid
    rw [funext eq]
    exact Q.resolved f hf bd h
  point z := decidable_of_iff (accepted bd ((compileGuard Q).num z))
    (by rw [← allowed_eq]; rfl)
  path v :=
    let p := (compileGuard Q).num.path v
    if e : bd = true then (p.eqRay (k 0)).iff (by rw [← allowed_eq,e]; rfl)
    else (p.le (k 0)).iff (by rw [← allowed_eq,Bool.eq_false_iff.mpr e]; rfl)
  trial strict m := P.test (F - Cost.const m) strict

/-- Output in the original integer variables, even after a change of frame. -/
def solveGuard [Encodable I] (h : Q.Easy bd) (F : Cost I) : Outcome (Q.region bd) F :=
  let P := guardPlan Q bd h
  (guardMethod Q bd h P F).optimize P.inhabited

/-- A negative classification concerns the family with extra free
variables. It supplies no verdict on a particular objective. -/
inductive Decision (Q : Guard I) (bd : Bool) : Type where
  | algorithm (ok : Q.Easy bd) (P : Plan (Q.region bd))
  | universal (hard : ¬Q.Easy bd)

def prepare [Encodable I] : Decision Q bd :=
  let _ := easy Q bd
  if h : Q.Easy bd then .algorithm h (guardPlan Q bd h)
  else .universal h

end Squares.One.Search
