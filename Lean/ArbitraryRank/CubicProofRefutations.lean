import CubicProofCompile

/-! Discharge the uniform power-sign refutation input using only the single-row S-unit estimates and real logarithm independence. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



namespace EffectiveUnits
variable {D : Dialect} (U : EffectiveUnits D)

def refutations (S : RealLogIndependence) : Refutations D where
  check x := decide (U.accepts x)
  computes := U.comp.decide
  sound m a l q t ht := Accept.sound (U := U) (z := t) (of_decide_eq_true ht)
  complete m a l q Y hy he hn := by
    obtain ⟨hp,hm⟩ := from_table hy
    obtain ⟨z,hz⟩ := U.accept_exists S hp (hm.symm ▸ he) hn
    exact ⟨z,decide_eq_true hz⟩

include U in
theorem reject_spec (S : RealLogIndependence) :
    ∃ f : Query → Bool, Computable f ∧
      (∀ m a l q t, f (m,a,l,q,t) = true → ¬SignQuery (array D m m a) (array D l m q)) ∧
      ∀ m a l q (Y : Fin m → Fin m → ℝ), expTable Y = array D m m a →
        LogEnvelope (Galois.realOp Y) → ¬SignQuery (array D m m a) (array D l m q) →
        ∃ t, f (m,a,l,q,t) = true := by
  let V := U.refutations S
  exact ⟨V.check,V.computes,V.sound,V.complete⟩

end EffectiveUnits

#print axioms EffectiveUnits.refutations
#print axioms EffectiveUnits.reject_spec
end CubicMin.Machine.Powers
