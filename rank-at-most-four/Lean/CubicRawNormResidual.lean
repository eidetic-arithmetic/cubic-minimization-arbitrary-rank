import CubicTernaryCellWitness
import CubicRawEssentialThreshold

namespace CubicRawNormResidual
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction RationalProjection OneRecessionDirection
open CubicRawWitnessBudget CubicRawRegularThreshold CubicEssentialCellDescent CubicOccupiedSlab
open CubicSignedNormThreshold CubicSignedBinaryThreshold CubicTernaryCellWitness CubicBinaryNormSlice
open CubicEssentialContact
variable {n : ℕ}

def cellCap (L : ℕ) := 4*coefficient^5*(L+6)^2
def packetCap (L : ℕ) := pureWidth (L+4) L (witnessWidth (L+4) L (cellCap L)+4)

theorem bounds (L n W : ℕ) (dim : n≤L+4) (small : W≤cellCap L) :
    let U := witnessWidth n L W
    U≤packetCap L ∧ pureWidth n L (U+4)≤packetCap L := by
  have param : parameter L W≤parameter L (cellCap L) := by
    unfold parameter CubicTernaryBinaryBridge.budget CubicDerivedTernaryChart.width CubicDerivedTernaryChart.parameterBits
      CubicDerivedTernaryChart.entryBits CubicDerivedTernaryChart.embeddingBits CubicTernaryPacketFields.width
      CubicTernaryResidualPresentation.orderBits CubicTernaryResidualPresentation.shiftBits
      CubicTernaryShortTranslation.bits CubicPinnedQuartics.denBits CubicTernaryAffineNorm.affineBits sizeBound
    dsimp only; omega
  have sw (n m L U U' : ℕ) (h : n ≤ m) (u : U ≤ U') : CubicSliceRowBits.sliceWidth n L U≤CubicSliceRowBits.sliceWidth m L U' := by
    unfold CubicSliceRowBits.sliceWidth CubicSliceRowBits.nextWidth; gcongr
  have wide : witnessWidth n L W≤witnessWidth (L+4) L (cellCap L) := by
    unfold witnessWidth CubicSignedNormThreshold.chartWidth; gcongr; apply sw <;> assumption
  have enc : pureWidth n L (witnessWidth n L W+4)≤packetCap L := by
    unfold pureWidth packetCap; unfold pureWidth; gcongr; apply sw <;> omega
  exact ⟨(show witnessWidth n L W≤pureWidth n L (witnessWidth n L W+4) by unfold pureWidth; omega).trans enc,enc⟩

def Checked (P : List (Inequality n)) (f : Objective n) (t : ℚ) :=
  CubicRawEssentialThreshold.Accepted P f t ∨
  ∃ w≤packetCap (inputBits P f t), PointPass P f t w ∨
    (inputBits P f t≤w ∧ 2≤w ∧ BinaryPass P f t w)

def Four (P : List (Inequality n)) (f : Objective n) (t : ℚ) :=
  ∃ (c : Cell n) (W : ℕ) (u : Fin c.rays.length → ℕ),
    c.rays.length=4 ∧ 4≤rank P ∧ W≤cellCap (inputBits P f t) ∧ Fits P c W ∧
    evaluate f (param c.anchor c.rays u)≤t ∧
    Core (CubicRawRegularThreshold.chart c f t) (sizeBound (inputBits P f t) W+1) ∧
    ¬CubicScalarResidual.Favorable (CubicRawRegularThreshold.chart c f t) (sizeBound (inputBits P f t) W+1)

theorem sound (P : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank P≤4)
    (ok : Checked P f t) : ∃ x : Point n,inPoly P (rational x) ∧ evaluate f x≤t := by
  rcases ok with raw|⟨w,_,⟨x,sz,h,_⟩|⟨large,two,b,c,h,_⟩⟩
  · exact (CubicRawEssentialThreshold.reduction P f t r).mpr (Or.inl raw)
  · exact ⟨x,(gates P f t x _ r (by unfold pointWidth; omega) (fun i => Nat.size_le.mp (sz i))).1.mp h⟩
  · exact (raw_spec P f t w large two b c).1 h

theorem reduction (P : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank P≤4) :
    (∃ x : Point n,inPoly P (rational x) ∧ evaluate f x≤t) ↔ Checked P f t ∨ Four P f t := by
  constructor
  · intro yes
    rcases (CubicRawEssentialThreshold.reduction_within P f t r).mp yes with raw|⟨c,W,u,dim,w,fit,hit,core,bad⟩
    · exact Or.inl (Or.inl raw)
    · have cap := w.trans (CubicRawEssentialThreshold.polynomial_width P f t r)
      have lim := core.1.1
      by_cases three : c.rays.length=3
      · have hb := bounds (inputBits P f t) n W (by have := dimension P f t; omega) cap
        rcases CubicTernaryCellWitness.cell P f t r c W fit three core u hit with h|h
        · exact Or.inl (Or.inr ⟨_,hb.1,Or.inl h⟩)
        · exact Or.inl (Or.inr ⟨_,hb.2,Or.inr ⟨by unfold pureWidth; omega,by unfold pureWidth; omega,h⟩⟩)
      · exact Or.inr ⟨c,W,u,by omega,by omega,cap,fit,hit,core,bad⟩
  · rintro (ok|⟨c,W,u,_,_,_,fit,hit,_⟩)
    · exact sound P f t r ok
    · exact ⟨_,CubicCellBitBounds.chart_feasible _ _ fit.1 fit.2.1 u,hit⟩

theorem rankThree (P : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank P≤3) :
    (∃ x : Point n,inPoly P (rational x) ∧ evaluate f x≤t) ↔ Checked P f t := by
  rw [reduction P f t (by omega)]
  exact or_iff_left (by rintro ⟨c,W,u,_,four,_⟩; omega)
end CubicRawNormResidual
