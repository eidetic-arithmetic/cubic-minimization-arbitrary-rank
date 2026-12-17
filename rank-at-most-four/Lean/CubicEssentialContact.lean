import CubicRadicalSlab
import CubicRawInteriorThreshold
import CubicScalarNormFacet

namespace CubicEssentialContact
open CubicPolyhedra CubicIntegerJets CubicRadicalKernel CubicExactCriticalChart
open CubicSingularJoins CubicPenaltyLimit CubicCriticalQuartic CubicDeformedBox
open CubicFourBoundaryLocus CubicSurfaceField CubicInteriorCellDescent
open CubicScalarNormFacet CubicSecondOrder TernaryLeading CubicIntegralChart
variable {n : ℕ}

def Full (g : Input n) := ¬∃ v : Point n,v≠0 ∧ InKernel (objective g) (rational v)

attribute [local irreducible] CubicBoundedRadical.find RankThreeMinimum.solve

theorem no_radical (g : Input 4) (full : Full g) : CubicBoundedRadical.four (objective g)=none := by
  have spec := CubicBoundedRadical.characterization (objective g)
  cases h : CubicBoundedRadical.find (objective g) with
  | none => rw [CubicBoundedRadical.four,h]; rfl
  | some v =>
    rw [h] at spec; obtain ⟨⟨i,pos⟩,ker,_⟩ := spec
    exact (full ⟨v,fun e => (ne_of_gt pos) (congrFun e i),ker⟩).elim

theorem scalar (g : Input 4) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S)
    (ex : Exceptional g (CubicShortConeDirection.multiplier*(S+1))) (full : Full g)
    (irr : Irreducible (CubicSingularJoins.leading (objective g) : Poly 4 ℂ)) (outside : ¬Interior g)
    (j : Fin 4) (d : CubicDeformedBox.V 4) (hd : d∈locus (test g j)) :
    ∃ (k : Fin 4) (v : V4 ℚ) (b : ℚ),d k=0 ∧ (∀ i,i≠k → 0<d i) ∧ v k≠0 ∧ 0<b ∧
      ∀ x : V4 ℝ,cubic (objective g) castQ x=cubic (objective g) castQ (foot k (liftR v) x)+(b:ℝ)*(x k)^3 := by
  have co := ex.2.2.2.2.1
  have cop : copositive (objective g) := fun u p => (CubicGeometricJets.leading g u) ▸ co u p
  obtain ⟨sg,one⟩ := CubicQuaternaryContactField.singular_at g j cop d hd
  obtain ⟨⟨nf,deg,_,ind⟩,_⟩ := CubicQuaternaryContactField.field g j S m ex irr d hd
  letI := nf
  obtain ⟨k,dz⟩ : ∃ i,d i=0 := by
    by_contra! h; exact outside ⟨irr,j,d,hd,fun i => lt_of_le_of_ne (hd.1.1 i) (Ne.symm (h i))⟩
  have face : TernaryLeading.face d := ⟨fun i => ⟨hd.1.1 i,hd.1.2 i⟩,j,one⟩
  have dg : ¬∀ u : V4 ℝ,u∉Submodule.span ℝ {d} → 0<polar (objective g) castQ u d := fun h =>
    ex.2.2.1 rfl ⟨d,j,hd.1,one,⟨k,dz⟩,sg,fun u p => (cop u p).trans_eq (CubicBoundaryEscape.same_form (objective g) u),h⟩
  obtain ⟨v,b,hv,hb,e⟩ := at_facet _ irr (no_radical g full) cop (CubicShortConeDirection.no_singular_plane g S m ex irr)
    d k dz face sg deg ind dg
  exact ⟨k,v,b,dz,fun i ne => lt_of_le_of_ne (hd.1.1 i) (Ne.symm ((facet_envelope d deg ind k dz).2 i ne)),hv,hb,e⟩

def Core (g : Input n) (S : ℕ) := Exceptional g (CubicShortConeDirection.multiplier*(S+1)) ∧
  Full g ∧ ¬CubicRawConeThreshold.Cones g ∧ Irreducible (CubicSingularJoins.leading (objective g) : Poly n ℚ) ∧
  (n=3 → ¬Irreducible (CubicSingularJoins.leading (objective g) : Poly n ℂ)) ∧
  (n=4 → Irreducible (CubicSingularJoins.leading (objective g) : Poly n ℂ) ∧ ¬Interior g)

theorem classify (g : Input n) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S)
    (ex : Exceptional g (CubicShortConeDirection.multiplier*(S+1))) :
    (¬Full g) ∨ (n=4 ∧ Interior g) ∨ Core g S := by
  by_cases full : Full g
  · obtain ⟨cones,irr⟩ := CubicRawConeThreshold.properties g S m ex
    by_cases interior : n=4 ∧ Interior g
    · exact Or.inr (Or.inl interior)
    · refine Or.inr (Or.inr ⟨ex,full,cones,irr,?_,?_⟩)
      · rintro rfl; exact CubicTernaryResidual.geometric_reducibility g S m ex
      · rintro rfl
        exact ⟨by by_contra red; exact full (CubicRadicalHeight.geom g irr red),fun h => interior ⟨rfl,h⟩⟩
  · exact Or.inl full
end CubicEssentialContact
