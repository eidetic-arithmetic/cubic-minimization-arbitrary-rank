import CubicIsolatedContactHeight
import CubicFourBoundaryLocus

namespace CubicQuaternaryContactField
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality
open CubicShiftedJets CubicCriticalQuartic CubicGeometricJets CubicCriticalTail CubicPenaltyLimit
open CubicExactCriticalChart CubicSurfaceField CubicSingularJoins CubicSurfaceNodes CubicSecondOrder
open CubicTwoControlCones TernaryLeading NumberField Filter
open scoped Topology Polynomial

theorem singular_at {n : ℕ} (f : Input (n+1)) (j : Fin (n+1)) (cc : copositive (objective f))
    (x : V (n+1)) (hx : x∈locus (test f j)) : singular (objective f) x ∧ x j=1 := by
  have nn := cc x hx.1.1
  obtain ⟨c,g,_,one⟩ := (CubicCriticalQuartic.zero _ _ _ (by rw [CubicGeometricJets.leading]; exact nn)).mp hx.2
  rw [CubicGeometricJets.leading] at c; rw [gradient] at g
  exact ⟨fun y => (derivative_polar ..).symm.trans (inward_zero _ cc hx.1.1 c g y),one⟩

theorem finite (f : Input 4) (j : Fin 4) (cc : copositive (objective f))
    (irr : Irreducible (CubicSingularJoins.leading (objective f) : Poly 4 ℂ)) (plane : NoSingularPlane (objective f) ℂ) :
    (locus (test f j)).Finite := by
  classical
  by_contra infinite
  let e := Set.Infinite.natEmbedding _ infinite
  let d (i : Fin 5) : V 4 := (e i.val).val
  let v (i : Fin 5) := Complex.ofRealHom ∘ d i
  have h (i) := singular_at f j cc (d i) (e i.val).property
  have inj : Function.Injective v := by
    intro a b eq
    apply Fin.ext; apply e.injective; apply Subtype.ext
    exact funext fun i => Complex.ofReal_injective (congrFun eq i)
  have ind := independent (objective f) irr plane j v (fun i => by simp [v,Function.comp_def,(h i).2])
    inj (fun i => (map_singular Complex.ofRealHom _ _).mpr (h i).1)
  have cap := ind.fintype_card_le_finrank; simp [Vec] at cap

/-- Every normalized exact-contact point on a geometrically irreducible
residual surface has a cubic field with one real place, on the boundary as
well as in the interior. Its coordinates have coefficient-only root heights. -/
theorem field (f : Input 4) (j : Fin 4) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (ex : Exceptional f (CubicShortConeDirection.multiplier*(S+1)))
    (irr : Irreducible (CubicSingularJoins.leading (objective f) : Poly 4 ℂ))
    (x : V 4) (hx : x∈locus (test f j)) :
    (∃ _ : NumberField (coordField x),Module.finrank ℚ (coordField x)=3 ∧ InfinitePlace.nrRealPlaces (coordField x)=1 ∧
      LinearIndependent ℂ (fun φ : coordField x →+* ℂ => φ ∘ coord x)) ∧
    ∀ i,∃ F : Polynomial ℤ,F≠0 ∧ (∀ k,|F.coeff k|≤(2:ℤ)^CubicPinnedQuartics.denBits (2*S+8)) ∧
      (F.map (Int.castRingHom ℝ)).IsRoot (x i) := by
  classical
  have co := ex.2.2.2.2.1
  have cc : copositive (objective f) := fun y nn => (CubicGeometricJets.leading f y) ▸ co y nn
  have iso := CubicShortConeDirection.no_singular_plane f S m ex irr
  have fin := finite f j cc irr iso
  have nr : ¬CubicFourBoundaryLocus.RationalPoint x := by
    rintro ⟨v,eq⟩; exact ex.2.2.2.1 (CubicIsolatedContactHeight.short f le_rfl j S m co fin x hx v (fun i => (eq i).symm))
  refine ⟨?_,CubicIsolatedContactHeight.finite_root f le_rfl j S m co fin x hx⟩
  obtain ⟨sg,one⟩ := singular_at f j cc x hx
  have face : TernaryLeading.face x := ⟨fun i => ⟨hx.1.1 i,hx.1.2 i⟩,j,one⟩
  by_cases bd : ∃ k,x k=0
  · obtain ⟨nf,deg,ind⟩ := CubicFourBoundaryLocus.facet_cubic_field _ cc irr iso x face bd sg nr
    letI := nf
    exact ⟨nf,deg,CubicFourBoundaryLocus.facet_signature _ cc irr x hx.1.1 sg deg ind,ind⟩
  have pos (i) : 0<x i := lt_of_le_of_ne (hx.1.1 i) (fun h => bd ⟨i,h.symm⟩)
  have near : ∀ᶠ y in 𝓝 x,∀ i,0<y i := eventually_all.mpr (fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (pos i)))
  have nn : ∀ᶠ y in 𝓝 x,0≤cubic (objective f) castQ y := by
    filter_upwards [near] with y h; rw [←CubicBoundaryEscape.same_form]; exact cc _ fun i => (h i).le
  have z := (CubicCriticalQuartic.zero _ _ _ (co x hx.1.1)).mp hx.2
  obtain ⟨nf,deg,real,ind,_⟩ := isolated_field (objective f) j x one
    (by rw [←CubicBoundaryEscape.same_form,←CubicGeometricJets.leading]; exact z.1) nn irr iso
  letI := nf
  refine ⟨nf,deg.resolve_left (fun d => nr ?_),real,ind⟩
  have bot := IntermediateField.finrank_eq_one_iff.mp d
  have rat (i) : ∃ q : ℚ,(q:ℝ)=x i := by
    have h := (coord x i).property
    change x i∈coordField x at h; rw [bot] at h; exact IntermediateField.mem_bot.mp h
  choose q eq using rat; exact ⟨q,fun i => (eq i).symm⟩

end CubicQuaternaryContactField
