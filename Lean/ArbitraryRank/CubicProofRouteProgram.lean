import CubicProofPrior
import CubicProofRoute
import CubicProofTests

/-! Compilation of the universal real tests that connect a reduced problem to earlier proofs. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {m v u b s z r : A → ℕ} {hm : Knows A m}
  {x : (p : A) → Space (Fin (m p))}

theorem routesProgram (hm : Knows A m) (hz : Knows A z) (hr : Knows A r) (hv : Knows A v)
    {F : (p : A) → Space (Fin (m p)) → Prop}
    (h : ∀ {B : Context} (j : Pull D B A) (y : (p : B) → Space (Fin (m (j p)))),
      Vector D (Shape.fin (j.known hm)) y → Says D B (fun p => F (j p) (y p))) :
    Says D A (fun p => Routes D (prior (pages (z p)) (r p)) (v p) (F p)) := by
  unfold Routes
  refine Says.allV (Shape.fin hm) ?_
  intro B j y hy hst
  exact (partProgram (j.known hv) hy hst).imp ((h j y hy).imp
    (prior_test (j.known hz) (j.known hr) (j.known hv) hy))

theorem topsProgram (D : Dialect) (hm : Knows A m) (hz : Knows A z) (hr : Knows A r)
    (hv : Knows A v) (hu : Knows A u) (hb : Knows A b) (hs : Knows A s) :
    Says D A (fun p => Tops D (prior (pages (z p)) (r p)) (v p) (u p) (b p)
      (readSystem D (m p) (s p))) := by
  unfold Tops
  refine (strictSystemProgram D hs m).imp (Says.allZ (Shape.fin hm) hb ?_)
  intro B j y hy _ _
  refine (memberProgram (j.known hv) hy).imp ((memberProgram (j.known hu) hy).no.imp ?_)
  refine routesProgram (j.known hm) (j.known hz) (j.known hr) (j.known hv) ?_
  intro C k w hw
  exact leadingProgram (k.known (j.known hs)) (hy.pull k) hw

theorem shiftProgram (hz : Knows A z) (hr : Knows A r) (hv : Knows A v) (hs : Knows A s)
    (hx : Vector D (Shape.fin hm) x) :
    Says D A (fun p => Routes D (prior (pages (z p)) (r p)) (v p)
      (fun y => (readSystem D (m p) (s p)).polynomial (x p * y))) := by
  refine routesProgram hm hz hr hv ?_
  intro B j y hy
  refine polynomialProgram (hm := j.known hm) (x := fun p => x (j p) * y p) (j.known hs) ?_
  intro C k i hi
  exact ((hx.pull j) k i hi).mul (hy k i hi)

#print axioms routesProgram
#print axioms topsProgram
#print axioms shiftProgram
end CubicMin.Machine.Powers
