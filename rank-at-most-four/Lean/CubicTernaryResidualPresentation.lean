import CubicTernaryAffineNorm

namespace CubicTernaryResidualPresentation
open CubicPolyhedra CubicIntegerJets CubicEssentialContact CubicSingularJoins CubicSurfaceField
open CubicDeformedBox CubicCriticalQuartic CubicPenaltyLimit CubicIntegralChart CubicCompactInequality
open CubicGeometricJets CubicSecondOrder NumberField TernaryConjugateAxes CubicTernaryAffineNorm
open scoped Polynomial

def shiftBits (S : ℕ) := CubicTernaryShortTranslation.bits S
def orderBits (S : ℕ) := CubicPinnedQuartics.denBits (2*S+8)

/-- All data come from the coefficients of a residual chart; the contact, field,
translation and affine drift are conclusions of the theorem. -/
theorem presentation (g : Input 3) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S) (core : Core g S) :
    ∃ (d : V 3) (_ : NumberField (coordField d)) (b : Basis (Fin 3) ℚ (coordField d)) (κ : ℚ)
      (D : ℤ) (s row : Point 3) (h E : ℤ),
      Module.finrank ℚ (coordField d)=3 ∧ (∀ i,0<d i ∧ (b i:ℝ)=d i) ∧ κ≠0 ∧
      (∃ φ : coordField d →+* ℂ,¬ComplexEmbedding.IsReal φ) ∧
      0<D ∧ D≤(2:ℤ)^shiftBits S ∧ (∀ i,|s i|≤(2:ℤ)^shiftBits S) ∧
      |h|≤(2:ℤ)^affineBits S (shiftBits S) ∧ (∀ i,|row i|≤(2:ℤ)^affineBits S (shiftBits S)) ∧
      E≠0 ∧ |E|≤(2:ℤ)^(3*orderBits S) ∧ (∀ i,IsIntegral ℤ ((E:coordField d)*b i)) ∧
      (∀ (φ : coordField d →+* ℂ) i,‖φ ((E:coordField d)*b i)‖≤(2:ℝ)^(4*orderBits S+1)) ∧
      (∀ x : Point 3,∃! z : coordField d,traceCoordinates (b : Fin 3 → coordField d) z=rational (arg D s x)) ∧
      ∀ (x : Point 3) (z : coordField d),traceCoordinates (b : Fin 3 → coordField d) z=rational (arg D s x) →
        (D:ℚ)^3*(evalZ g x:ℚ)=κ*Algebra.norm ℚ z+((h+CubicShortKernel.pair row x:ℤ):ℚ) := by
  obtain ⟨d,⟨box,j,top⟩,hc,hg,hq⟩ := core.1.2.2.2.2.2.2
  have co := core.1.2.2.2.2.1
  have hd : d∈locus (test g j) := ⟨box,(CubicCriticalQuartic.zero g j d (co d box.1)).mpr ⟨hc,hg,hq,top⟩⟩
  obtain ⟨nf,b,κ,degree,basis,kn,emb,bij,norm,E,en,eb,integral,large⟩ :=
    CubicTernaryTracePresentation.norm g S m core j d hd
  letI := nf
  obtain ⟨w,wfit⟩ := CubicTernaryShortTranslation.exists_shift g S m core j d hd
  obtain ⟨D,s,dp,ds,ss,eq⟩ := CubicTernaryShortTranslation.short g S m core.2.1 w wfit
  have bounds := sizes g D s S (shiftBits S) m ((abs_of_pos dp).trans_le ds) ss
  have short : CubicTwoSupportHeight.width S≤CubicShortConeDirection.multiplier*(S+1) :=
    (CubicCriticalSupport.twelve S).trans (Nat.mul_le_mul_right _ (by decide : 12≤CubicShortConeDirection.multiplier))
  have pos := CubicCriticalSupport.ternary g S _ m short core.1 d ⟨box,j,top⟩ hc hg hq
  refine ⟨d,nf,b,κ,D,s,_,_,E,degree,fun i => ⟨pos i,basis i⟩,kn,emb,dp,ds,ss,bounds.1,bounds.2,
    en,eb,integral,large,?_,?_⟩
  · intro x; obtain ⟨z,e⟩ := bij.2 (rational (arg D s x))
    exact ⟨z,e,fun z' e' => bij.1 (e'.trans e.symm)⟩
  · intro x z e
    have q := norm z; rw [e,←lead_eq] at q
    have a := affine g D s dp eq x
    have a' : D^3*evalZ g x=leadZ g (arg D s x)+
        (CubicTernaryAffineNorm.residual g D s 0+CubicShortKernel.pair
          (fun i => CubicTernaryAffineNorm.residual g D s (TernarySlices.axisZ i)-CubicTernaryAffineNorm.residual g D s 0) x) :=
      by unfold CubicTernaryAffineNorm.residual at a ⊢; omega
    rw [←q]; exact_mod_cast a'
end CubicTernaryResidualPresentation
