import CubicTernaryContactField
import CubicIntegralCoordinates
namespace CubicTernaryTracePresentation
open CubicPolyhedra CubicIntegerJets CubicEssentialContact CubicSingularJoins CubicSurfaceField
open CubicDeformedBox CubicCriticalQuartic CubicPenaltyLimit CubicIntegralChart CubicCompactInequality
open CubicGeometricJets CubicSecondOrder NumberField TernaryConjugateAxes
open scoped Polynomial
theorem field (g : Input 3) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S) (core : Core g S)
    (j : Fin 3) (d : V 3) (hd : d∈locus (test g j)) :
    ∃ _ : NumberField (coordField d),Module.finrank ℚ (coordField d)=3 ∧
      LinearIndependent ℚ (coord d) := by
  classical
  obtain ⟨E,rep⟩ := CubicTernaryTriangle.coordinates g core
  have co := core.1.2.2.2.2.1
  have cop : copositive (objective g) := fun y h => (CubicGeometricJets.leading g y) ▸ co y h
  obtain ⟨sg,one⟩ := CubicQuaternaryContactField.singular_at g j cop d hd
  let T : Set (Fin 3 × ℚ) := {(j,1)}
  let pts (r : Fin 3) := ((E.symm (CubicTernaryTriangle.axis r)) j)⁻¹ • E.symm (CubicTernaryTriangle.axis r)
  have chart : sectionSet ℂ (objective g) T ⊆ Set.range pts := by
    intro y hy; have h : singular (objective g) y ∧ y j=1 := by simpa [sectionSet,T] using hy
    obtain ⟨r,e⟩ := CubicTernaryTriangle.normalized _ E rep y h.1 j h.2; exact ⟨r,e.symm⟩
  have fin := (Set.finite_range pts).subset chart
  have mem : d∈sectionSet ℝ (objective g) T := by simp [sectionSet,T,sg,one]
  have cx : Complex.ofRealHom ∘ d∈sectionSet ℂ (objective g) T := by
    have h := (map_singular Complex.ofRealHom _ _).mpr sg
    simpa [sectionSet,T,h,Function.comp_apply,one]
  let F := coordField d
  letI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ)).mp (algebraic_of_finite _ T fin _ cx i))
  letI : NumberField F := {}
  have liftmem (φ : F →+* ℂ) : φ ∘ coord d∈sectionSet ℂ (objective g) T := by
    have s0 : singular (objective g) (coord d) := (map_singular (algebraMap F ℝ) (objective g) _).mp sg
    have s1 := (map_singular φ (objective g) _).mpr s0
    have dj : coord d j=1 := Subtype.ext one
    simp [sectionSet,T,s1,Function.comp_apply,dj]
  choose ix e using fun φ => chart (liftmem φ)
  have inj : Function.Injective ix := by
    intro φ ψ h
    have same := (e φ).symm.trans ((congrArg pts h).trans (e ψ))
    apply (RingHom.equivRatAlgHom : (_ →+* ℂ) ≃ (_ →ₐ[ℚ] ℂ)).injective
    apply IntermediateField.adjoin_algHom_ext; rintro _ ⟨i,rfl⟩; exact congrFun same i
  have high := Fintype.card_le_of_injective ix inj
  rw [Embeddings.card,Fintype.card_fin] at high
  have li : LinearIndependent ℚ (coord d) := by
    apply Fintype.linearIndependent_iff.mpr; intro w h i
    have zero := congrArg (algebraMap F ℝ) h
    have e : TernaryAffineDescent.linearR w d=0 := by simpa [TernaryAffineDescent.linearR,Algebra.smul_def] using zero
    exact congrFun (CubicTernaryContactField.independent g S m core j d hd w e) i
  have low := li.fintype_card_le_finrank; rw [Fintype.card_fin] at low
  exact ⟨inferInstance,le_antisymm high low,li⟩

theorem norm (g : Input 3) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S) (core : Core g S)
    (j : Fin 3) (d : V 3) (hd : d∈locus (test g j)) :
    ∃ (_ : NumberField (coordField d)) (b : Basis (Fin 3) ℚ (coordField d)) (κ : ℚ),
      Module.finrank ℚ (coordField d)=3 ∧ (∀ i,(b i:ℝ)=d i) ∧ κ≠0 ∧
      (∃ φ : coordField d →+* ℂ,¬ComplexEmbedding.IsReal φ) ∧ Function.Bijective (traceMap (b : Fin 3 → coordField d)) ∧
      (∀ z : coordField d,H (objective g) (traceCoordinates (b : Fin 3 → coordField d) z)=κ*Algebra.norm ℚ z) ∧
      ∃ D : ℤ,D≠0 ∧ |D|≤(2:ℤ)^(3*CubicPinnedQuartics.denBits (2*S+8)) ∧
        (∀ i,IsIntegral ℤ ((D:coordField d)*b i)) ∧ ∀ (φ : coordField d →+* ℂ) i,
          ‖φ ((D:coordField d)*b i)‖≤(2:ℝ)^(4*CubicPinnedQuartics.denBits (2*S+8)+1) := by
  classical
  obtain ⟨nf,deg,li⟩ := field g S m core j d hd
  letI := nf
  let F := coordField d
  let b := basisOfLinearIndependentOfCardEqFinrank li (by simp [deg])
  have hb (i) : (b i:ℝ)=d i := by simp [b,coord]
  have co := core.1.2.2.2.2.1
  have cop : copositive (objective g) := fun y h => (CubicGeometricJets.leading g y) ▸ co y h
  obtain ⟨sg,one⟩ := CubicQuaternaryContactField.singular_at g j cop d hd
  have hs (v : Fin 3 → ℚ) : TernaryRationalZero.derivH (objective g) d (CubicFieldQuadraticJet.ratVec v)=0 := by
    rw [←CubicTernaryContactField.deriv_eq,CubicTwoControlCones.derivative_polar,sg]
  have hJ (i : Fin 3) : J (objective g) (b : Fin 3 → F) (TernaryConjugateAxes.axis i)=0 := by
    apply (algebraMap F ℝ).injective
    rw [mapJ,map_zero]
    have hv : (fun k => algebraMap F ℝ (TernaryConjugateAxes.axis (R:=F) i k))=CubicFieldQuadraticJet.ratVec (TernaryConjugateAxes.axis (R:=ℚ) i) := by
      ext k; by_cases eq : k=i <;> simp [TernaryConjugateAxes.axis,eq,CubicFieldQuadraticJet.ratVec]
    rw [hv,show (fun k => algebraMap F ℝ (b k))=d from funext hb,J_real,hs]
  let κ := H (objective g) (fun i => Algebra.trace ℚ F (b i))
  have factor (z : F) : H (objective g) (traceCoordinates (b : Fin 3 → F) z)=κ*Algebra.norm ℚ z := by
    have h := trace_norm (objective g) (b : Fin 3 → F) deg hJ z
    have eq : traceCoordinates (b : Fin 3 → F) (1:F)=(fun i => Algebra.trace ℚ F (b i)) := by
      funext i; change Algebra.trace ℚ F (1*b i)=_; rw [one_mul]
    rw [h,eq]
  have bij := trace_bijective b deg
  have non : κ≠0 := by
    intro h; apply core.2.2.2.1.ne_zero; apply MvPolynomial.funext; intro x
    obtain ⟨z,e⟩ := bij.2 x
    have f := factor z; change H (objective g) (traceMap (b : Fin 3 → F) z)=_ at f
    rw [e,h,zero_mul] at f; rw [eval_leading,map_zero]
    apply (algebraMap ℚ ℝ).injective
    rw [CubicSurfaceField.cubic_cast,map_zero,←CubicBoundaryEscape.same_form,←H_real]
    exact (mapH (algebraMap ℚ ℝ) (objective g) x).symm.trans (by rw [f,map_zero])
  obtain ⟨c,grad,q,top⟩ := (CubicCriticalQuartic.zero _ _ _ (co d hd.1.1)).mp hd.2
  have short : CubicTwoSupportHeight.width S≤CubicShortConeDirection.multiplier*(S+1) := (CubicCriticalSupport.twelve S).trans
    (Nat.mul_le_mul_right _ (by decide : 12≤CubicShortConeDirection.multiplier))
  have pos := CubicCriticalSupport.ternary g S _ m short core.1 d ⟨hd.1,j,top⟩ c grad q
  have sig := CubicCriticalSignature.nonreal (objective g) cop b deg (fun i => by rw [hb]; exact pos i) (fun v => by rw [show (fun i => ((b i:F):ℝ))=d from funext hb]; exact hs v) non
  obtain ⟨D,dn,ds,integ,all⟩ := CubicIntegralCoordinates.common (b : Fin 3 → F) (algebraMap F ℝ) (CubicPinnedQuartics.denBits (2*S+8))
    (fun i => by rw [show algebraMap F ℝ (b i)=d i from hb i]; exact CubicIsolatedContactHeight.finite_root g (by decide) j S m co (CubicTernaryTriangle.finite g core j) d hd i)
  exact ⟨nf,b,κ,deg,hb,non,sig,bij,factor,D,dn,by simpa [Nat.mul_comm] using ds,integ,by simpa [Nat.mul_comm] using all⟩
end CubicTernaryTracePresentation
