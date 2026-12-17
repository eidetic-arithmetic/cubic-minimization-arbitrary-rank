import CubicScalarSlabHeight
import CubicRawInteriorThreshold
namespace CubicScalarResidual
open CubicPolyhedra CubicIntegerJets CubicRadicalHeight CubicScalarJetHeight CubicScalarDifference
open CubicExactCriticalChart CubicQuadraticThreshold CubicThresholdSlices CubicEssentialContact
open CubicCriticalCellDescent CubicPenaltyLimit CubicCriticalQuartic CubicDeformedBox
open CubicSurfaceField CubicScalarNormFacet CubicSingularJoins TernarySlices
variable {n : ℕ}

def Compatible (g : Input 4) (S : ℕ) := ∃ (k : Fin 4) (s : Point 4) (a : ℚ) (p : TernaryQuadratic.Aff 4),
    (∀ i,|s i|≤(2:ℤ)^rayBits S) ∧ DifferenceData (objective g) k s a p ∧
    ∀ i,i≠k → back g s 0≤back g s (axisZ i)

def Favorable (g : Input n) (S : ℕ) := ∃ eq : n=4,Compatible (eq ▸ g) S

theorem step (g : Input n) (r : n≤4) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S)
    (x : Point n) (hx : Hit g x) :
    Step g (nextWidth CubicShortConeDirection.multiplier S+CubicScalarSlabHeight.width S) ∨
    Exceptional g (CubicShortConeDirection.multiplier*(S+1)) ∧ ¬Favorable g S := by
  rcases reduction g r S (CubicShortConeDirection.multiplier*(S+1)) m x hx with done|ex
  · exact Or.inl (CubicThresholdSlices.widen _ (Nat.le_add_right ..) done)
  by_cases pos : Favorable g S
  · obtain ⟨rfl,k,s,a,p,sb,data,sign⟩ := pos
    obtain ⟨y,hy,low,i,small⟩ := CubicScalarSlabHeight.descent g k s a p data S _ m sb sign x hx.1
    have le := hx.2; rw [CubicIntegerDifference.eval_int] at le
    have hit : Hit g y := ⟨hy,by rw [CubicIntegerDifference.eval_int]; exact (by exact_mod_cast low : (evalZ g y:ℝ)≤evalZ g x).trans le⟩
    exact Or.inl (CubicThresholdSlices.widen g (Nat.le_add_left ..) (show Step g (CubicScalarSlabHeight.width S) from ⟨y,hit,Or.inr ⟨i,small⟩⟩))
  · exact Or.inr ⟨ex,pos⟩

theorem coupled (g : Input 4) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S)
    (core : Core g S) (bad : ¬Favorable g S) (j : Fin 4) (d : CubicDeformedBox.V 4) (hd : d∈locus (test g j)) :
    ∃ (k : Fin 4) (s : Point 4) (a : ℚ) (p : TernaryQuadratic.Aff 4),
      d k=0 ∧ (∀ i,i≠k → 0<d i) ∧ (∀ i,|s i|≤(2:ℤ)^rayBits S) ∧ DifferenceData (objective g) k s a p ∧
      (∃ i,i≠k ∧ back g s (axisZ i)<back g s 0) ∧ (∑ i,(p.a i:ℝ)*d i)≠0 := by
  obtain ⟨ex,full,_,_,_,tail⟩ := core
  obtain ⟨irr,no⟩ := tail rfl
  obtain ⟨k,v,a,dz,pos,vk,ap,shape⟩ := scalar g S m ex full irr no j d hd
  obtain ⟨s,_,sb,_,p,data⟩ := CubicShortScalarShear.shear g S m full k v a vk ap shape
  have sign : ¬∀ i,i≠k → back g s 0≤back g s (axisZ i) := fun h => bad ⟨rfl,k,s,a,p,sb,data,h⟩
  push_neg at sign
  refine ⟨k,s,a,p,dz,pos,sb,data,sign,?_⟩
  intro zero
  obtain ⟨⟨nf,deg,_,ind⟩,_⟩ := CubicQuaternaryContactField.field g j S m ex irr d hd
  letI := nf
  obtain ⟨i,ne,down⟩ := sign
  have z := vanishing_row d k dz deg ind p.a zero i ne
  have val (y : Point 4) : (back g s y:ℚ)=a*((y k:ℚ)^3-((y k:ℚ)-(s k:ℚ))^3)-p.val y := by
    change ((evalZ g y-evalZ g (y-s):ℤ):ℚ)=_; rw [Int.cast_sub,correct_eval,correct_eval]; exact data.2.2 y
  have e : (back g s (axisZ i):ℚ)=(back g s 0:ℚ) := by
    rw [val,val,TernaryQuadratic.Aff.val,TernaryQuadratic.Aff.val,CubicRadicalKernel.dot_axis,z]
    simp [axisZ,Ne.symm ne,RationalProjection.dot,rational]
  exact down.ne (by exact_mod_cast e)
end CubicScalarResidual
