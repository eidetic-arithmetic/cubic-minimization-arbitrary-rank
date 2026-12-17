import CubicBinaryCriticalHeight
import CubicThresholdSlices
import CubicAxisThreshold
import CubicDegreeDrop

namespace CubicTwoRayThreshold
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open CubicChartWitness CubicTranslatedSublevel CubicQuadraticThreshold CubicThresholdSlices CubicBinaryCriticalHeight

def sideWidth (S : ℕ) := chartWidth S+pointBits S+witnessWidth 2 S+
  CubicConcaveDirection.pointWidth 2 S (rayBits S)+rayBits S
def width (S : ℕ) := 4*sideWidth S+S+13

theorem width_linear (S : ℕ) : width S≤width 1*(S+1) := by
  simp only [width,sideWidth,chartWidth,CubicBoxHeight.rankFourWidth,pointBits,sides,interiorBits,
    CubicZeroFaceGap.shiftBits,CubicRealSublevel.bitWidth,witnessWidth,CubicConcaveDirection.pointWidth,
    CubicConcaveDirection.originBits,rayBits]
  ring_nf; omega

theorem step (f : Input 2) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S) (x : Point 2) (h : Hit f x) :
    Step f (sideWidth S) := by
  classical
  rcases regular_or_adverse f (by decide) S m x h with step|⟨cop,u,s,z,grad,q⟩
  · exact widen f (by unfold sideWidth; omega) step
  by_cases nonzero : BinaryCriticalRays.Nonzero (CubicBinaryProfile.profile f)
  · obtain ⟨v,c,small⟩ := CubicBinaryCriticalHeight.critical f S m nonzero cop u s z grad q
    have co : CubicSecondOrder.copositive (objective f) := by
      intro w hw; rw [←CubicGeometricJets.leading]; exact cop w hw
    obtain ⟨y,hit,all|⟨j,one⟩⟩ := CubicConcaveDirection.representative f (by decide) S _ m v c.1 c.2.1 small
      (CubicConcaveDirection.critical_concave f co v c) x h
    · exact widen f (by unfold sideWidth; omega) ⟨y,hit,Or.inl all⟩
    · exact widen f (by unfold sideWidth; omega) (show Step f (rayBits S) from ⟨y,hit,Or.inr ⟨j,one⟩⟩)
  · have zero (y : V 2) : value (part 3 f) y=0 := (CubicBinaryProfile.form_eq ..).trans (CubicBinaryProfile.zero_form _ nonzero ..)
    obtain ⟨y,hit,all⟩ := CubicDegreeDrop.small_point f (by decide) S m zero x h
    exact widen f (by unfold sideWidth; omega) ⟨y,hit,Or.inl all⟩

/-- All cubic thresholds in at most two orthant variables admit a point of
width linear in the logarithm of the total absolute coefficient mass. -/
theorem small_point (n : ℕ) (r : n≤2) (f : Input n) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (x : Point n) (h : Hit f x) : ∃ z,Hit f z ∧ boundedPoint (width S) z := by
  interval_cases n
  · exact ⟨x,h,fun i => i.elim0⟩
  · obtain ⟨y,hit,b⟩ := CubicAxisThreshold.small_point f S m x h
    exact ⟨y,hit,fun i => (b i).trans (pow_le_pow_right₀ (by decide) (by unfold width; omega))⟩
  · have eq : width S=sideWidth S+(3*sideWidth S+S+13) := by unfold width; omega
    rw [eq]; exact lift_slice f S _ _ m (step f S m x h) (fun g a y b => CubicAxisThreshold.small_point g _ a y b)

end CubicTwoRayThreshold
