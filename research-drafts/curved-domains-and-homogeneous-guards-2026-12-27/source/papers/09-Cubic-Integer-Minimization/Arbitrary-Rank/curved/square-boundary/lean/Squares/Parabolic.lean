import Squares.IdentityTest
import Squares.Covers

/-!
Use opposite samples before dividing by two. This gives integer tests for
the curvature, the linear price, and the denominator without any promise
about which frame was guessed.
-/

namespace Squares.One.Search.Parabolic
open Cubic
variable {N : Type} [DecidableEq N] (q : Cost.Input N)

def c := 2*q 0
def a := q (unitZ .x) + q (-unitZ .x) - c q
def b := q (unitZ .x) - q (-unitZ .x)
def d := c q - 2*q (unitZ .t)

def normal : Cost.Input N :=
  Cost.monom (a q) [.x,.x] (by simp) + Cost.monom (b q) [.x] (by simp) +
    Cost.const (c q) - Cost.monom (d q) [.t] (by simp)

theorem normal_val (z) :
    normal q z = a q*z .x^2 + b q*z .x + c q - d q*z .t := by
  simp [normal,sq]

def Fits := 0 < a q ∧ 0 < d q ∧ ∀ z, q.mul 2 z = normal q z

instance [Fintype N] : Decidable (Fits q) :=
  let _ := (q.mul 2).same (normal q)
  inferInstanceAs (Decidable (0 < a q ∧ 0 < d q ∧ ∀ z, q.mul 2 z = normal q z))

theorem fits {A D : ℚ} (B C : ℚ) (ha : 0 < A) (hd : 0 < D)
    (e : ∀ z, (q z : ℚ) = A*(z .x:ℚ)^2 + B*z .x + C - D*z .t) : Fits q := by
  have hc : (c q : ℚ) = 2*C := by simp [c,e]
  have h1 : (a q : ℚ) = 2*A := by simp [a,hc,e,unitZ]; ring
  have h2 : (b q : ℚ) = 2*B := by simp [b,e,unitZ]; ring
  have h3 : (d q : ℚ) = 2*D := by simp [d,hc,e,unitZ]; ring
  refine ⟨Int.cast_pos.mp (show 0 < (a q:ℚ) by rw [h1]; positivity),
    Int.cast_pos.mp (show 0 < (d q:ℚ) by rw [h3]; positivity),?_⟩
  intro z
  rw [Cost.mul_run,normal_val,← Int.cast_inj (α := ℚ)]
  push_cast
  rw [h1,h2,hc,h3,e]
  ring

theorem region (bd : Bool) (h : Fits q) :
    Cost.ratSet N bd (Cost.quadratic (a q) (b q) (c q)) (d q) = allowed q bd := by
  ext z
  have e := h.2.2 z
  rw [Cost.mul_run,normal_val] at e
  cases bd <;> simp only [Cost.ratSet,allowed,accepted,Set.mem_ofPred_eq,Bool.false_eq_true,
    ite_false,ite_true,Cost.quadratic,Curve.prod_run,Curve.plus_run,Curve.k_run,Curve.var_run,← sq]
    <;> omega

def plan [Fintype N] (bd : Bool) (h : Fits q) : Plan (allowed q bd) :=
  (Plan.parabola N bd _ (b q) (c q) _ h.1 h.2.1).congr (region q bd h)

end Squares.One.Search.Parabolic
