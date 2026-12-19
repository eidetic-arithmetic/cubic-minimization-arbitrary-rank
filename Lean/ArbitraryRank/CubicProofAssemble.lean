import CubicProofBranches

/-! Assemble every term pair and every exceptional value, then adjoin the current record. The common search radius is chosen before collecting the child proofs. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical
open PowerSystem Filter


namespace EffectiveUnits

variable {D : Dialect} {m v u s a b : ℕ} {M : Op (Fin m)} {d : SignDomain M}
  {U : EffectiveUnits D}

theorem rows_large (hm : LogEntries M) (h : LogEnvelope M) (hc : (readSystem D m s).Clean d)
    (hn : ¬(readSystem D m s).Feasible d) (ih : Down D (U.rule M a) d) (hv : plane m v = d.V)
    (b : ℕ) : AtLarge (U.rule M a) (fun c P => U.RowsOK M a P v s b c) := by
  unfold RowsOK RowOK
  refine AtLarge.every (U.grows _ _) fun j => AtLarge.after ?_
  exact drops hm h hc hn ih (U.grows _ _) hv j _

theorem derive (hm : LogEntries M) (hd : Displays (array D m m a) M)
    (h : LogEnvelope M) (hs : RealLogIndependence)
    (hc : (readSystem D m s).Clean d) (hn : ¬(readSystem D m s).Feasible d)
    (ih : Down D (U.rule M a) d) (hv : plane m v = d.V) :
    Derivable D (U.rule M a) v (readSystem D m s) := by
  obtain ⟨u,hu⟩ := plane_all d.small
  obtain ⟨n,hn'⟩ := valid_eventually hm d hv hu
  obtain ⟨b,t,ht⟩ := directions_exist hd hm.std h d (readSystem D m s)
  have hr := rows_large hm h hc hn ih hv b
  have ha := tops hm h hs hc hn ih (U.grows _ _) hv hu b
  obtain ⟨c,hc',hbc,hC⟩ :=
    ((eventually_ge_atTop n).and ((eventually_ge_atTop b).and hr)).exists
  apply append_step (u := u) (b := b) (t := t) (c := c)
  refine (hC.both (U.grows _ _) ha).weaken fun P hp =>
    ⟨hn' _ hc',?_,hbc,?_,?_,hp.1,hp.2⟩
  · rw [hv,hu]
    exact neat.mpr hc
  · rw [hv,hu]
    exact ht
  · exact fun x hx _ hxv hpass => hn ⟨x,hv ▸ hxv,hx,hpass⟩

end EffectiveUnits

#print axioms EffectiveUnits.rows_large
#print axioms EffectiveUnits.derive
end CubicMin.Machine.Powers
