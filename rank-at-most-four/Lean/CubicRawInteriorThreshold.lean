import CubicInteriorCellDescent
import CubicRawConeThreshold
import CubicTernaryResidual
namespace CubicRawInteriorThreshold
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction RationalProjection OneRecessionDirection
open CubicRawWitnessBudget CubicRawRegularThreshold CubicOccupiedSlab CubicExactCriticalChart
open CubicCriticalCellDescent CubicInteriorCellDescent
variable {n : ℕ}

def base (A : List (Inequality n)) (f : Objective n) (t : ℚ) := CubicRawCriticalLocus.width CubicShortConeDirection.multiplier A f t
def budget (A : List (Inequality n)) (f : Objective n) (t : ℚ) := (100*CubicInteriorShortSlice.sliceBits 1+100)*(inputBits A f t+base A f t+10)

theorem polynomial (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4) :
    budget A f t≤(100*CubicInteriorShortSlice.sliceBits 1+100)*(4*factor CubicShortConeDirection.multiplier^5+2)*(inputBits A f t+6)^2 := by
  have h := CubicRawCriticalLocus.polynomial_width CubicShortConeDirection.multiplier A f t r
  let L := inputBits A f t
  have k : L+10≤2*(L+6)^2 := by nlinarith
  unfold base at *
  unfold budget base
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith only [h,k]

def Three (A : List (Inequality n)) (f : Objective n) (t : ℚ) := ∃ (b : Cell n) (W : ℕ) (v : Fin b.rays.length → ℕ),
  W≤budget A f t ∧ b.rays.length≤3 ∧ Fits A b W ∧ evaluate f (param b.anchor b.rays v)≤t

def Four (A : List (Inequality n)) (f : Objective n) (t : ℚ) := ∃ (c : Cell n) (W : ℕ) (w : Fin c.rays.length → ℕ),
  W≤base A f t ∧ c.rays.length=4 ∧ Fits A c W ∧ evaluate f (param c.anchor c.rays w)≤t ∧
    let g := chart c f t
    Exceptional g (CubicShortConeDirection.multiplier*(sizeBound (inputBits A f t) W+2)) ∧
    ¬CubicRawConeThreshold.Cones g ∧ Irreducible (CubicSingularJoins.leading (CubicIntegerJets.objective g) :
      MvPolynomial (Fin c.rays.length) ℚ) ∧ ¬Interior g

theorem reduction (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4) :
    (∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t) ↔
    CubicRawCriticalLocus.Accepted CubicShortConeDirection.multiplier A f t ∨ Three A f t ∨ Four A f t := by
  let L := inputBits A f t
  have lo : base A f t≤budget A f t := by
    unfold budget
    have big : 0<100*CubicInteriorShortSlice.sliceBits 1+100 := by omega
    exact (by omega : base A f t≤L+base A f t+10).trans (Nat.le_mul_of_pos_left _ big)
  constructor
  · intro yes; rcases (CubicRawConeThreshold.reduction A f t r).mp yes with done|⟨c,W,w,small,fit,hit,e,cones,irr⟩
    · exact Or.inl done
    change W≤base A f t at small
    right
    by_cases k : c.rays.length=4
    · by_cases mode : Interior (chart c f t)
      · obtain ⟨b,v,count,fit',ok⟩ := CubicInteriorCellDescent.cell A f t c k W fit w hit e mode
        exact Or.inl ⟨b,_,v,(CubicInteriorCellDescent.linear L W).trans (Nat.mul_le_mul_left _ (by change L+W+10≤L+base A f t+10; omega)),count,fit',ok⟩
      · exact Or.inr ⟨c,W,w,small,k,fit,hit,e,cones,irr,mode⟩
    · exact Or.inl ⟨c,W,w,small.trans lo,by have h := e.1.2; omega,fit,hit⟩
  · rintro (accepted|⟨b,W,v,_,_,fit,hit⟩|⟨c,W,w,_,_,fit,hit,_⟩)
    · exact (CubicRawConeThreshold.reduction A f t r).mpr (Or.inl accepted)
    · exact ⟨_,CubicCellBitBounds.chart_feasible _ _ fit.1 fit.2.1 v,hit⟩
    · exact ⟨_,CubicCellBitBounds.chart_feasible _ _ fit.1 fit.2.1 w,hit⟩
end CubicRawInteriorThreshold
