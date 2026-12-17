import CubicScalarResidual
import CubicContactRowGap
namespace CubicScalarFacetBarrier
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality
open CubicShiftedJets CubicEssentialContact CubicContactRowGap CubicPenaltyLimit CubicCriticalQuartic
open CubicTranslatedSublevel CubicGeometricJets CubicSurfaceField TernaryLeading CubicCriticalTail
open CubicQuadraticThreshold CubicScalarJetHeight CubicScalarDifference TernarySlices CubicThresholdSlices

def correction (b : Point 4) (j : Fin 4) : Input 4 := List.ofFn (fun i => (b i,.quadratic i j))
def modified (g : Input 4) (b : Point 4) (j : Fin 4) := g++correction b j

theorem add_value (g : Input 4) (b : Point 4) (j : Fin 4) (x : V 4) :
    value (modified g b j) x=value g x+val b x*x j := by
  rw [modified,app_value]; congr 1
  simp [correction,cons_value,CubicShiftedJets.mon,val,Fin.sum_univ_four,value,CubicDeformedBox.eval,sparse,exponent,
    CubicMomentRows.power_add,CubicMomentRows.power_axis]; ring

theorem parts (g : Input 4) (b : Point 4) (j : Fin 4) :
    part 3 (modified g b j)=part 3 g ∧ inward (modified g b j)=inward g ∧
      part 2 (modified g b j)=modified (part 2 g) b j := by
  simp [modified,correction,part,deg,inward,inwardTerm]

theorem mass (g : Input 4) (b : Point 4) (j : Fin 4) (S T : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S)
    (h : ∀ i,|b i|≤(2:ℤ)^T) : CubicPolarChart.mass (modified g b j)≤(2:ℤ)^(S+T+3) := by
  have a : CubicPolarChart.mass (correction b j)=CubicMomentRows.weight (terms b) := by rfl
  have v := a.trans_le (magnitude b T h)
  have e : CubicPolarChart.mass (modified g b j)=CubicPolarChart.mass g+CubicPolarChart.mass (correction b j) := by simp [modified,CubicPolarChart.mass]
  have h₁ := m.trans (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show S≤S+T+2 by omega))
  have h₂ := v.trans (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show T+2≤S+T+2 by omega))
  rw [e,pow_succ]; omega

theorem regular (g : Input 4) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S) (core : Core g S)
    (j : Fin 4) (d : V 4) (hd : d∈locus (test g j)) (k : Fin 4) (dz : d k=0) (pos : ∀ i,i≠k → 0<d i)
    (b : Point 4) (slope : 0<val b d) : Regular (modified g b j) := by
  have cop := core.1.2.2.2.2.1
  have cc : CubicSecondOrder.copositive (objective g) := fun x hn => (CubicGeometricJets.leading g x) ▸ cop x hn
  have irr := (core.2.2.2.2.2 rfl).1
  obtain ⟨sg,one⟩ := CubicQuaternaryContactField.singular_at g j cc d hd
  have unique := unique_of_semidefinite _ j d one sg (CubicFourBoundaryLocus.facet_curvature _ cc d sg k dz pos) irr
    (CubicShortConeDirection.no_singular_plane g S m core.1 irr)
  intro y shell lead grad
  obtain ⟨p₃,pi,p₂⟩ := parts g b j
  rw [p₃] at lead; rw [pi,CubicGeometricJets.gradient] at grad; rw [p₂,add_value]
  have q := core.1.2.2.2.2.2.1 y shell.1 lead
  rw [CubicGeometricJets.leading] at lead
  have sy : CubicSingularJoins.singular (objective g) y := fun w => (CubicTwoControlCones.derivative_polar ..).symm.trans (inward_zero _ cc shell.1.1 lead grad w)
  have rep := unique y sy
  have yp : 0<y j := lt_of_le_of_ne (shell.1.1 j) (by
    intro z; have yn : y=0 := by simpa [←z] using rep
    obtain ⟨i,hi⟩ := shell.2; rw [yn] at hi; exact zero_ne_one hi)
  have e : val b y=y j*val b d := by
    unfold val; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    have h : y i=y j*d i := congrFun rep i
    linear_combination (b i:ℝ)*h
  rw [e]; exact add_pos_of_nonneg_of_pos q (mul_pos (mul_pos yp slope) yp)

theorem clipped (g : Input 4) (b : Point 4) (j : Fin 4) (S T : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S)
    (h : ∀ i,|b i|≤(2:ℤ)^T) (cop : ∀ x : V 4,(∀ i,0≤x i) → 0≤value (part 3 g) x)
    (reg : Regular (modified g b j)) (x : Point 4) (hx : Hit g x) (cut : val b (real x)≤0) :
    ∃ i,x i≤(2:ℤ)^pointBits (S+T+3) := by
  let y := real x
  have nn (i) : 0≤y i := by dsimp [y,real]; exact_mod_cast hx.1 i
  have low : value (modified g b j) y≤0 := by rw [add_value]; exact add_nonpos hx.2 (mul_nonpos_of_nonpos_of_nonneg cut (nn j))
  obtain all|⟨i,small⟩ := local_reduction _ le_rfl _ (mass g b j S T m h)
    (fun v hn => (parts g b j).1 ▸ cop v hn) reg y nn low
  · have z := all 0; dsimp only [y,real] at z; exact ⟨0,by exact_mod_cast z⟩
  · dsimp only [y,real] at small; exact ⟨i,(by exact_mod_cast small : x i≤(2:ℤ)^sides (S+T+3)).trans (pow_le_pow_right₀ (by decide) (by unfold pointBits; omega))⟩
end CubicScalarFacetBarrier
