import CubicProofInitial
import CubicProofComplete
import CubicProofPages

/-! A total certificate predicate with sound rejection for every input. The promise is needed only to obtain a certificate from infeasibility. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



namespace EffectiveUnits
variable {D : Dialect} {m a l q z : ℕ} {M : Op (Fin m)}
  {U : EffectiveUnits D}

def Accept (U : EffectiveUnits D) (m a l q z : ℕ) :=
  positiveBases D m a ∧ Verified (U.rule (baseMap D m a) a) (pages z) ∧
    Routes D (pages z) 0 (GoalSigns D m l q)

theorem Accept.sound (h : U.Accept m a l q z) :
    ¬SignQuery (array D m m a) (array D l m q) := by
  obtain ⟨hp,hv,ht⟩ := h
  have hd := base_display hp
  have hl := base_entries hp
  intro hs
  obtain ⟨x,_,hx,hx'⟩ := (initial_iff hd).mp hs
  exact ht.reject (verified_sound hv hd hl) hl hx (by rw [plane_zero];trivial)
    (by rw [plane_zero];trivial) ((initial_pass ..).mp hx')

theorem accept_exists (U : EffectiveUnits D) (hs : RealLogIndependence)
    (hp : positiveBases D m a) (he : LogEnvelope (baseMap D m a))
    (hn : ¬SignQuery (array D m m a) (array D l m q)) :
    ∃ z, U.Accept m a l q z := by
  have hd := base_display hp
  have hl := base_entries hp
  let d := SignDomain.start (baseMap D m a)
  have h₀ : ¬(initial D m l q).Projected d := by
    rintro ⟨x,hx,hz,y,hy,-,hxy⟩
    rw [show y = 0 from hy,add_zero] at hxy
    exact hn ((initial_iff hd).mpr ⟨x,hx,hz,hxy⟩)
  obtain ⟨P,hP,ht⟩ := U.complete hl hd he hs d 0 (plane_zero m) (initial D m l q) h₀
  obtain ⟨z,rfl⟩ := pages_all P
  refine ⟨z,hp,hP,fun y hy hv hg => ?_⟩
  obtain ⟨x,hx,hx',rfl⟩ := hv
  exact ht _ (Finset.Subset.refl _) _ hy ⟨_,hx,hx',rfl⟩
    (((initial D m l q).polynomial_exp _).mpr ((initial_pass ..).mpr hg))

end EffectiveUnits

#print axioms EffectiveUnits.Accept.sound
#print axioms EffectiveUnits.accept_exists
end CubicMin.Machine.Powers
