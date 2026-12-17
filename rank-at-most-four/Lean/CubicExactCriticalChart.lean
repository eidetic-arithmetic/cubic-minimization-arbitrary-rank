import CubicNegativeQuadraticHeight
import CubicRawTwoRayThreshold

namespace CubicExactCriticalChart
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open CubicQuadraticThreshold CubicChartWitness CubicTranslatedSublevel CubicThresholdSlices
variable {n : ℕ}

def ShortDirection (f : Input n) (R : ℕ) := ∃ v : Point n,v≠0 ∧ TernarySlices.nonneg v ∧
  (∀ i,|v i|≤(2:ℤ)^R) ∧ CubicConcaveDirection.Concave f v

def Exceptional (f : Input n) (R : ℕ) : Prop :=
  (3≤n ∧ n≤4) ∧ ¬CubicRealSublevel.Bounded f ∧ (n=4 → ¬CubicOccupiedSlab.Ordinary f) ∧
  ¬ShortDirection f R ∧ (∀ v : V n,(∀ i,0≤v i) → 0≤value (part 3 f) v) ∧
  (∀ v∈box n,value (part 3 f) v=0 → 0≤value (part 2 f) v) ∧
  ∃ v,Shell v ∧ value (part 3 f) v=0 ∧ value (inward f) v=0 ∧ value (part 2 f) v=0

def side (S R : ℕ) := CubicTwoRayThreshold.width S+CubicRealSublevel.bitWidth S+
  CubicOrdinarySlabHeight.widthBits S+chartWidth S+pointBits S+
  CubicNegativeQuadraticHeight.bitWidth S+CubicConcaveDirection.pointWidth 4 S R+R

theorem reduction (f : Input n) (r : n≤4) (S R : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (x : Point n) (h : Hit f x) : Step f (side S R) ∨ Exceptional f R := by
  classical
  by_cases two : n≤2
  · obtain ⟨y,hy,all⟩ := CubicTwoRayThreshold.small_point n two f S m x h
    exact Or.inl (widen f (by unfold side; omega) (show Step f (CubicTwoRayThreshold.width S) from ⟨y,hy,Or.inl all⟩))
  cases n with
  | zero => omega
  | succ k =>
    by_cases b : CubicRealSublevel.Bounded f
    · have ab (i) := CubicRealSublevel.bounded_bits f r S m b (real x) (fun i => by dsimp [real]; exact_mod_cast h.1 i) h.2 i
      apply Or.inl (widen f (by unfold side; omega : CubicRealSublevel.bitWidth S≤_) _)
      exact ⟨x,h,Or.inl (fun i => by have p := ab i; dsimp [real] at p; exact_mod_cast p)⟩
    by_cases o : k+1=4 ∧ CubicOccupiedSlab.Ordinary f
    · obtain ⟨y,nn,cost,j,short⟩ := CubicOccupiedSlab.small_coordinate f o.1 o.2 x h.1 S m
      have v : value f (real y)≤value f (real x) := by
        rw [CubicIntegerDifference.eval_int,CubicIntegerDifference.eval_int]; rw [←correct_eval,←correct_eval] at cost
        exact_mod_cast cost
      apply Or.inl (widen f (by unfold side; omega : CubicOrdinarySlabHeight.widthBits S≤_) _)
      exact ⟨y,⟨nn,v.trans h.2⟩,Or.inr ⟨j,short⟩⟩
    by_cases d : ShortDirection f R
    · obtain ⟨v,nz,nn,sz,concave⟩ := d
      have le : CubicConcaveDirection.pointWidth (k+1) S R≤CubicConcaveDirection.pointWidth 4 S R := by
        have p := Nat.pow_le_pow_right (by unfold multiplier; omega : 0 < multiplier) r
        simp only [CubicConcaveDirection.pointWidth,CubicConcaveDirection.originBits,witnessWidth]
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p)) _) _) _
      obtain ⟨y,hit,all|⟨j,sm⟩⟩ := CubicConcaveDirection.representative f r S R m v nz nn sz concave x h
      · exact Or.inl (widen f (le.trans (by unfold side; omega)) ⟨y,hit,Or.inl all⟩)
      · exact Or.inl (widen f (by unfold side; omega : R≤_) ⟨y,hit,Or.inr ⟨j,sm⟩⟩)
    rcases regular_or_adverse f r S m x h with done|⟨cop,u,sh,z,inw,low⟩
    · exact Or.inl (widen f (by unfold side; omega) done)
    by_cases neg : ∃ v∈box (k+1),value (part 3 f) v=0 ∧ value (part 2 f) v<0
    · obtain ⟨v,cv,zero,q⟩ := neg
      obtain ⟨y,ok,all⟩ := CubicNegativeQuadraticHeight.small_point f r S m cop v cv zero q
      exact Or.inl (widen f (by unfold side; omega : CubicNegativeQuadraticHeight.bitWidth S≤_) ⟨y,ok,Or.inl all⟩)
    push_neg at neg
    exact Or.inr ⟨⟨by omega,r⟩,b,fun four h => o ⟨four,h⟩,d,cop,neg,u,sh,z,inw,le_antisymm low (neg u sh.1 z)⟩

end CubicExactCriticalChart
