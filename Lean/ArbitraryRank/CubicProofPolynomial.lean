import CubicProofRow

/-! Single real-order programs for the polynomial tests of a decoded system and each of its leading systems. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {m r s : A → ℕ} {hm : Knows A m}
  {x v : (p : A) → Space (Fin (m p))}

theorem leadingRow (hr : Knows A r) (hv : Vector D (Shape.fin hm) v)
    (hx : Vector D (Shape.fin hm) x) :
    Expr D A (fun p => ((readRow D (m p) (r p)).leading (v p)).laurent (x p)) := by
  refine Expr.sum (countKnown hr) ?_
  intro B j i hi
  have hc := coeffProgram (D := D) (j.known hr) (i := i) hi
  have hp := highProgram D (j.known hr) (hv.pull j) (i := i) hi
  have hL := monoProgram (exponentKnown (j.known hr) (i := i) hi) (hx.pull j)
  refine ((hp.ite hc Expr.zero).mul hL).congr fun p => ?_
  refine congrArg₂ (fun a b : ℝ* => a*b) ?_
    (monomial (exponent (r (j p)) (i p)) (x (j p)) (linear_int _ _)).symm
  simp only [PowerRow.leading]
  congr 1

theorem polynomialProgram (hs : Knows A s) (hx : Vector D (Shape.fin hm) x) :
    Says D A (fun p => (readSystem D (m p) (s p)).polynomial (x p)) := by
  unfold PowerSystem.polynomial
  refine Says.each (countKnown hs) ?_
  intro B j i hi
  have ht := strictProgram (D := D) (j.known hs) (j := i) hi
  have hu := rowProgram (rowAtKnown (j.known hs) (j := i) hi) (hx.pull j)
  refine ((ht.both hu.pos).either (ht.no.both (hu.eq Expr.zero))).congr fun p => ?_
  by_cases he : strictAt (s (j p)) (i p) = true <;> simp [readSystem,he] <;> rfl

theorem leadingProgram (hs : Knows A s) (hv : Vector D (Shape.fin hm) v)
    (hx : Vector D (Shape.fin hm) x) :
    Says D A (fun p => ((readSystem D (m p) (s p)).leading (v p)).polynomial (x p)) := by
  simp only [PowerSystem.polynomial,PowerSystem.leading,ite_true]
  refine Says.each (countKnown hs) ?_
  intro B j i hi
  exact (leadingRow (rowAtKnown (j.known hs) (j := i) hi) (hv.pull j) (hx.pull j)).pos

theorem strictSystemProgram (D : Dialect) (hs : Knows A s) (m : A → ℕ) :
    Says D A (fun p => (readSystem D (m p) (s p)).Strict) := by
  unfold PowerSystem.Strict
  refine Says.each (countKnown hs) ?_
  intro B j i hi
  exact strictProgram (j.known hs) (j := i) hi

#print axioms leadingRow
#print axioms polynomialProgram
#print axioms leadingProgram
end CubicMin.Machine.Powers
