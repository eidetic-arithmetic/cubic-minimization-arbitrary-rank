import CubicProofRouteProgram
import CubicProofWeight

/-! Compile containment on the homogeneous kernel and transfer on every bounded representative of a prescribed nonzero ratio. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {z r v s w c i k : A → ℕ} {a : A → ℝ*}

theorem exp_one {x : ℝ*} : exponential x = 1 ↔ x = 0 := by
  rw [← exponential_zero,exponential_strict.injective.eq_iff]

namespace Data

theorem send (q : Data D A) (hz : Knows A z) (hr : Knows A r) (hv : Knows A v)
    (hw : Knows A w) (hc : Knows A c) (hs : Knows A s)
    (hi : Knows A i) (hk : Knows A k) (ha : Expr D A a) :
    Says D A (fun p => Send D (q.M p) (prior (pages (z p)) (r p)) (v p) (w p) (c p)
      (readSystem D (q.m p) (s p)) (linear (q.m p) (i p) - linear (q.m p) (k p)) (a p)) := by
  unfold Send
  refine Says.both (Says.allZ q.axes hc ?_) (Says.allZ q.axes hc ?_)
  · intro B j x hx hj hb
    have ht := (q.pull j).expDiff (j.known hi) (j.known hk) hx (j.known hc) hj hb
    have he := (ht.eq Expr.one).congr (fun _ => exp_one)
    exact (memberProgram (j.known hv) hx).imp (he.imp
      ((memberProgram (j.known hw) hx).both
        ((q.pull j).image (j.known hw) hx (j.known hc) hj hb)))
  intro B j x hx hj hb
  have ht := (q.pull j).expDiff (j.known hi) (j.known hk) hx (j.known hc) hj hb
  exact (memberProgram (j.known hv) hx).imp ((ht.eq (ha.pull j)).imp
    (shiftProgram (j.known hz) (j.known hr) (j.known hw) (j.known hs)
      ((q.pull j).evaluate hx (j.known hc) hj hb)))

theorem drop (q : Data D A) (hz : Knows A z) (hr : Knows A r) (hv : Knows A v)
    (hc : Knows A c) (hs : Knows A s) (hi : Knows A i) (hk : Knows A k) (ha : Expr D A a) :
    Says D A (fun p => Drop D (q.M p) (prior (pages (z p)) (r p)) (v p) (c p)
      (readSystem D (q.m p) (s p)) (linear (q.m p) (i p) - linear (q.m p) (k p)) (a p)) := by
  unfold Drop
  refine (certProgram hv (q.ratio hi hk) ha hc).both (Says.existsThrough hc ?_)
  intro B j w hw
  exact (q.pull j).send (j.known hz) (j.known hr) (j.known hv) hw (j.known hc)
    (j.known hs) (j.known hi) (j.known hk) (ha.pull j)

end Data

#print axioms Data.send
#print axioms Data.drop
end CubicMin.Machine.Powers
