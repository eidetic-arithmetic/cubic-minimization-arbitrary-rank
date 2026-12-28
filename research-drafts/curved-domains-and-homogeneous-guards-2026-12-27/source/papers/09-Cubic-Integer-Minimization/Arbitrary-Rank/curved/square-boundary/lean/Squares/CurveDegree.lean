import Squares.WeightedCurve

/-! The projection step does not change the sharp degree of the displayed
Horner section. -/
noncomputable section
namespace Squares.One
open Polynomial
variable {I : Type} {d : ℕ}

theorem LiftBase.degree (L : LiftBase I) (x m : ℤ[X])
    (hx : x.natDegree ≤ d) (hm : m.natDegree ≤ d) (i) :
    (L.curve x m i).natDegree ≤ 2*d := by
  unfold curve
  have add {p q : ℤ[X]} (hp : p.natDegree ≤ 2*d) (hq : q.natDegree ≤ 2*d) :
      (p+q).natDegree ≤ 2*d := (natDegree_add_le _ _).trans (max_le hp hq)
  have term (p : ℤ[X]) (c : ℤ) (hp : p.natDegree ≤ 2*d) :
      (p*C c).natDegree ≤ 2*d := natDegree_mul_le.trans (by rw [natDegree_C,add_zero]; exact hp)
  refine add (add (add (add (by rw [natDegree_C]; omega)
    (term _ _ (by omega))) (term _ _ (by omega))) (term _ _ ?_)) (term _ _ ?_)
  all_goals rw [natDegree_pow]; omega

namespace Readings
variable {D : Set (I → ℤ)} (S : Readings D)

def peak (I : Type) (d : ℕ) : Joint I d := .inr ⟨.w (pos none 0),by simp⟩

theorem curve_degree (hd : 2 ≤ d) (x : ℤ[X]) (hx : x.natDegree = 1) (a : Fin d → ℤ) :
    (∀ i, (S.curve x a i).natDegree ≤ 3*d) ∧
    (S.curve x a (peak I d)).natDegree = 3*d := by
  let p := C S.N*x
  have hp : p.natDegree = 1 := by
    rw [show p = _ from rfl,natDegree_mul (C_ne_zero.mpr S.pn.ne')
      (ne_zero_of_natDegree_gt (show 0 < x.natDegree by omega)),natDegree_C,hx]
  have ha (i) : (constants a i).natDegree = 0 := natDegree_C _
  have hm : (x*code p (constants a) 1).natDegree ≤ d := by
    apply natDegree_mul_le.trans
    rw [hx,(degree_code hp ha 1 (by omega)).1]
    omega
  obtain ⟨hl,he⟩ := degree_lift (by omega : 1 ≤ d) hp ha
  refine ⟨fun i => ?_,he⟩
  rcases i with i | i
  · exact (S.L.degree x _ (by omega : x.natDegree ≤ d) hm i).trans (by omega)
  change (if i.val = .x then x else pack (exactPoint p (constants a)) i.val).natDegree ≤ _
  split
  · omega
  exact hl _

end Readings
end Squares.One
