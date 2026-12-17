import CubicRawNormResidual
namespace CubicRankFourShortWitness
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction RationalProjection OneRecessionDirection
open CubicRawWitnessBudget CubicRawRegularThreshold CubicEssentialCellDescent CubicOccupiedSlab
open CubicSignedNormThreshold CubicSignedBinaryThreshold CubicTernaryCellWitness CubicBinaryNormSlice
open CubicRawNormResidual
variable {n : ℕ}

theorem complete (P : List (Inequality n)) (f : Objective n) (t : ℚ) (rank4 : rank P≤4) :
    (∃ x : Point n,inPoly P (rational x) ∧ evaluate f x≤t) ↔ Checked P f t := by
  constructor
  · intro yes
    rcases (CubicRawEssentialThreshold.reduction_ternary P f t rank4).mp yes with raw|⟨c,W,u,dim,w,fit,hit,core,_⟩
    · exact Or.inl raw
    · have lim := core.1.1
      have three : c.rays.length=3 := by omega
      have hb := CubicRawNormResidual.bounds (inputBits P f t) n W (by have := dimension P f t; omega)
        (w.trans (CubicRawEssentialThreshold.polynomial_width P f t rank4))
      rcases cell P f t rank4 c W fit three core u hit with h|h
      · exact Or.inr ⟨_,hb.1,Or.inl h⟩
      · exact Or.inr ⟨_,hb.2,Or.inr ⟨by unfold pureWidth; omega,by unfold pureWidth; omega,h⟩⟩
  · exact sound P f t rank4
end CubicRankFourShortWitness
