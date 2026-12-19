import CubicProofAssemble
import CubicProofIndex

/-! Completeness of the finite record proof system on its precise logarithm promise, without testing that promise. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



namespace EffectiveUnits
variable {D : Dialect} {m v a : ℕ} {M : Op (Fin m)} {d : SignDomain M}
  {U : EffectiveUnits D}

theorem clean_complete (hm : LogEntries M) (hd : Displays (array D m m a) M)
    (h : LogEnvelope M) (hs : RealLogIndependence) (ih : Down D (U.rule M a) d)
    (hv : plane m v = d.V) (S : PowerSystem (Fin m)) (hc : S.Clean d) (hn : ¬S.Feasible d) :
    Derivable D (U.rule M a) v S := by
  obtain ⟨s,⟨e⟩⟩ := system_all D S
  have he : ¬(readSystem D m s).Feasible d := by
    rintro ⟨x,hx,hz,hp⟩
    exact hn ⟨x,hx,hz,(e.pass _).mp hp⟩
  have ht := derive hm hd h hs (e.clean hc) he ih hv
  refine BuildsProof.weaken ht fun P hp y hy hy' hsy => ?_
  obtain ⟨z,hz,hz',rfl⟩ := hy'
  exact hp _ hy ⟨_,hz,hz',rfl⟩ (((readSystem D m s).polynomial_exp _).mpr
    ((e.pass _).mpr ((S.polynomial_exp _).mp hsy)))

theorem complete (U : EffectiveUnits D) (hm : LogEntries M) (hd : Displays (array D m m a) M)
    (h : LogEnvelope M) (hs : RealLogIndependence) (d : SignDomain M) :
    CompleteAt D (U.rule M a) d := by
  generalize he : d.degree = n
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    have hd' : Down D (U.rule M a) d := fun e hl => ih _ (hl.trans_eq he) e rfl
    exact project_rule (U.grows _ _) hm.std (fun _ hv => clean_complete hm hd h hs hd' hv)

end EffectiveUnits

#print axioms EffectiveUnits.clean_complete
#print axioms EffectiveUnits.complete
end CubicMin.Machine.Powers
