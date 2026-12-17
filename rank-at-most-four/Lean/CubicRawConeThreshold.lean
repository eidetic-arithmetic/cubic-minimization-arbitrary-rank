import CubicShortConeDirection

namespace CubicRawConeThreshold
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction RationalProjection OneRecessionDirection
open CubicSmallFeasibleCells CubicRawWitnessBudget CubicRawRegularThreshold CubicOccupiedSlab CubicCriticalCellDescent
open CubicExactCriticalChart CubicIntegerJets CubicIntegralChart
variable {n : ℕ}

def Cones : {k : ℕ} → Input k → Prop
  | 0,_ => True
  | _+1,g => CubicPolyhedralSingularCone.rationalCones (objective g)

theorem properties {k : ℕ} (f : Input k) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (e : Exceptional f (CubicShortConeDirection.multiplier*(S+1))) :
    ¬Cones f ∧ Irreducible (CubicSingularJoins.leading (objective f) : MvPolynomial (Fin k) ℚ) := by
  cases k with
  | zero => have h := e.1.1; omega
  | succ k => exact ⟨CubicShortConeDirection.excluded f S m e,CubicShortConeDirection.irreducible f S m e⟩

def Remaining (A : List (Inequality n)) (f : Objective n) (t : ℚ) (B : ℕ) :=
  ∃ (c : Cell n) (W : ℕ) (w : Fin c.rays.length → ℕ),W≤B ∧ Fits A c W ∧ evaluate f (param c.anchor c.rays w)≤t ∧
    let g := chart c f t
    Exceptional g (CubicShortConeDirection.multiplier*(sizeBound (inputBits A f t) W+2)) ∧ ¬Cones g ∧
      Irreducible (CubicSingularJoins.leading (objective g) : MvPolynomial (Fin c.rays.length) ℚ)

theorem reduction (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4) :
    (∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t) ↔
    CubicRawCriticalLocus.Accepted CubicShortConeDirection.multiplier A f t ∨
    Remaining A f t (CubicRawCriticalLocus.width CubicShortConeDirection.multiplier A f t) := by
  rw [CubicRawCriticalLocus.reduction _ _ _ _ r]; apply or_congr_right
  constructor
  · rintro ⟨c,W,w,sz,fit,hit,e⟩
    let S := sizeBound (inputBits A f t) W+1
    let g := chart c f t
    have a := mass_bits A f t c W e.1.2 fit.2.2.1 fit.2.2.2
    have b : CubicPolarChart.mass g≤(2:ℤ)^S := by
      rw [(CubicRawBoundedThreshold.parts g 0).2,pow_succ]; linarith only [a.1,a.2]
    exact ⟨c,W,w,sz,fit,hit,e,properties g S b e⟩
  · rintro ⟨c,W,w,sz,fit,hit,e,_⟩; exact ⟨c,W,w,sz,fit,hit,e⟩

end CubicRawConeThreshold
