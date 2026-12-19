import CubicProofInput
import CubicProofExponent

/-! Evaluation at a bounded integer vector has algebraic field expressions although the intervening matrix consists of logarithms. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {D : Dialect} {A : Context} {b : A → ℕ}

theorem eval_exp {ι : Type} [Fintype ι] (M : Op ι) {x : Space ι} (hx : ZedV x) (i : ι) :
    exponentiate (M x) i = ∏ j, exponential (M (unitV j) i) ^ (hx j).choose := by
  rw [exponentiate,Elim.expand,exponential_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← exponential_int,← (hx j).choose_spec,mul_comm]
  rfl

theorem Data.evaluate (q : Data D A) {x : (p : A) → Space (Fin (q.m p))}
    (hx : Vector D q.axes x) (hb : Knows A b) (hz : ∀ p, ZedV (x p)) (hs : ∀ p, Box (b p) (x p)) :
    Vector D q.axes (fun p => exponentiate (q.M p (x p))) := by
  intro B j i hi
  refine Expr.congr ?_ fun p => (eval_exp (q.M (j p)) (hz (j p)) (i p)).symm
  refine Expr.prod (j.known q.hm) ?_
  intro C k l hl
  let t := j.thenDo k
  have hu := (q.pull t).coefficient (i := fun p => i (k p)) (k := l) (k.known hi) hl
  exact boundedPower hu (t.known hb) (fun p => (hz (t p) (l p)).choose)
    ((hx t l hl).congr fun p => (hz _ _).choose_spec) fun p => by
      rw [← (hz (t p) (l p)).choose_spec]
      exact hs _ _

#print axioms eval_exp
#print axioms Data.evaluate
end CubicMin.Machine.Powers
