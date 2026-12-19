import CubicCoordinates
import CubicRealLevels
import CubicRealTorus
import CubicRankProgram

/-! An linear_int form code serves both as a linear functional and as the corresponding Laurent monomial. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {m : ℕ} {l : Form (Fin m)}

def linear (m r : ℕ) : Form (Fin m) := RCF.Level.row (point m r)

theorem linear_int (m r : ℕ) : IntL (linear m r) := RCF.Level.int _

theorem linear_all (hl : IntL l) : ∃ r, linear m r = l := by
  choose a ha using hl
  refine ⟨pointCode a,LinearMap.ext fun x => ?_⟩
  rw [linear,point_code,RCF.Level.eval,Form.expand l]
  exact Finset.sum_congr rfl fun i _ => by rw [ha,mul_comm]

def mono (m r : ℕ) (x : Space (Fin m)) := ∏ i, x i ^ point m r i

theorem monomial (r : ℕ) (x : Space (Fin m)) (hl : IntL (linear m r)) :
    character _ hl x = mono m r x := by
  apply Finset.prod_congr rfl
  intro i _
  have he := (hl i).choose_spec
  have ht : point m r i = (hl i).choose :=
    Int.cast_injective (α := ℝ*) ((RCF.Level.coeff _ _).symm.trans he)
  rw [ht]

theorem mono_exp (r : ℕ) (x : Space (Fin m)) :
    mono m r (exponentiate x) = exponential (linear m r x) := by
  rw [← monomial r _ (linear_int _ _),character_exp]

variable {A : Context} {D : Dialect} {n r : A → ℕ}
  {hn : Knows A n} {x : (p : A) → Space (Fin (n p))}

theorem linearProgram (hr : Knows A r) (hx : Vector D (Shape.fin hn) x) :
    Expr D A (fun p => linear (n p) (r p) (x p)) := by
  simp only [linear,RCF.Level.eval]
  refine Expr.sum hn ?_
  intro B j i hi
  exact (Expr.signed ((j.known hr).field hi)).mul (hx j i hi)

theorem monoProgram (hr : Knows A r) (hx : Vector D (Shape.fin hn) x) :
    Expr D A (fun p => mono (n p) (r p) (x p)) := by
  unfold mono
  refine Expr.prod hn ?_
  intro B j i hi
  exact (hx j i hi).integerPower ((j.known hr).field hi)

#print axioms linear_all
#print axioms monomial
#print axioms mono_exp
#print axioms linearProgram
#print axioms monoProgram
end CubicMin.Machine.Powers
