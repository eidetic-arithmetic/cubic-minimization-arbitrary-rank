import CubicScalarFacetBarrier
import CubicScalarSlopeLevel

namespace CubicCoupledFacetWidth
open CubicPolyhedra CubicIntegerJets CubicCompactInequality CubicIntegralChart CubicDeformedBox
open CubicQuadraticThreshold CubicScalarDifference CubicScalarJetHeight CubicTranslatedSublevel
open CubicThresholdSlices CubicEssentialContact CubicPenaltyLimit CubicCriticalQuartic TernarySlices
open CubicContactRowGap CubicScalarSlopeLevel

def clipWidth (S R : ℕ) := let T := fieldBits S R; pointBits (S+T+3)+R+T+4
def width (S : ℕ) := let R := CubicRadicalHeight.rayBits S; clipWidth S R+exponent S (fieldBits S R)+R

/-- Order-theoretic bookkeeping for the existing `Correct` specification.
A feasible representative whose value does not increase preserves an actual
minimum. This does not infer optimality from a threshold certificate. -/
theorem minimum_transfer {X Y : Type*} [LinearOrder Y] {f : X → Y}
    {D : X → Prop} {x y : X}
    (optimal : IntegerLineOptimizer.Correct f D (.minimum x))
    (feasible : D y) (cost : f y≤f x) :
    IntegerLineOptimizer.Correct f D (.minimum y) ∧ f y=f x := by
  exact ⟨⟨feasible,fun z hz => cost.trans (optimal.2 z hz)⟩,
    le_antisymm cost (optimal.2 y feasible)⟩

/-- The signed-shear descent retains its comparison with the incoming value.
The comparison polynomial bounds a coordinate of the same point; it is never
substituted for the original objective in the returned result. -/
theorem above_cost (g : Input 4) (S R : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S)
    (k j : Fin 4) (s : Point 4) (a : ℚ) (p : TernaryQuadratic.Aff 4)
    (data : DifferenceData (objective g) k s a p) (sb : ∀ i,|s i|≤(2:ℤ)^R)
    (cop : ∀ x : V 4,(∀ i,0≤x i) → 0≤value (CubicShiftedJets.part 3 g) x)
    (reg : Regular (CubicScalarFacetBarrier.modified g (row g s) j)) (x : Point 4) (hx : Hit g x) :
    ∃ y,Hit g y ∧ evalZ g y≤evalZ g x ∧ ∃ i,y i≤(2:ℤ)^clipWidth S R := by
  let T := fieldBits S R
  let B := clipWidth S R
  have u {a : ℕ} (h : a≤B) : (2:ℤ)^a≤2^B := pow_le_pow_right₀ (by decide) h
  obtain ⟨cs,bs,_⟩ := sizes g s k S R m sb
  by_cases cut : val (row g s) (real x)≤0
  · obtain ⟨i,small⟩ := CubicScalarFacetBarrier.clipped g _ j S T m bs cop reg x hx cut
    exact ⟨x,hx,le_rfl,i,small.trans (u (by dsimp only [B,T,clipWidth]; omega))⟩
  by_cases thin : ∃ i,x i≤(2:ℤ)^B
  · exact ⟨x,hx,le_rfl,thin⟩
  push_neg at thin
  have nn (i) : 0≤(x-s) i := by
    change 0≤x i-s i
    exact sub_nonneg.mpr (((le_abs_self _).trans ((sb i).trans (u (by dsimp only [B,clipWidth]; omega)))).trans (thin i).le)
  have rowpos : 0<CubicShortKernel.pair (row g s) x := by
    have up := lt_of_not_ge cut
    unfold val real at up; exact_mod_cast up
  obtain ⟨ap,eq⟩ := interpolate g k s a p data
  let A := back g s (axisZ k+axisZ k)-2*back g s (axisZ k)+back g s 0
  let v := x k
  have a1 : 1≤A := ap
  have big := (u (show T+2≤B by dsimp only [B,T,clipWidth]; omega)).trans (thin k).le
  rw [pow_add] at big
  have hh := one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=T)
  have vbig : 2*(2:ℤ)^T+2≤v := by dsimp only [v]; norm_num at big; omega
  have vnn : 0≤v := hx.1 k
  have cmin : -(2:ℤ)^T≤back g s 0 := (abs_le.mp cs).1
  have nz := mul_nonneg (sub_nonneg.mpr a1) (mul_nonneg vnn (by omega : 0≤v-1))
  have sq := mul_nonneg (by omega : 0≤v-1) (by omega : 0≤v-1)
  have e : 2*back g s x=A*(v^2-v)+2*(back g s 0+CubicShortKernel.pair (row g s) x) := eq x
  have low : evalZ g (x-s)≤evalZ g x := by
    have : 0≤back g s x := by nlinarith only [nz,sq,rowpos,e,cmin,vbig]
    exact sub_nonneg.mp this
  have hy : Hit g (x-s) := ⟨nn,by
    have h := hx.2; rw [CubicIntegerDifference.eval_int] at h ⊢; exact (by exact_mod_cast low : (evalZ g (x-s):ℝ)≤evalZ g x).trans h⟩
  obtain ⟨y,hit,cost,small⟩ := above_cost g S R m k j s a p data sb cop reg (x-s) hy
  exact ⟨y,hit,cost.trans low,small⟩
termination_by (x k).toNat
decreasing_by
  have p := data.1; have n := nn k
  change 0≤x k-s k at n; change (x k-s k).toNat<(x k).toNat; omega

/-- Backward-compatible threshold form of `above_cost`. -/
theorem above (g : Input 4) (S R : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S)
    (k j : Fin 4) (s : Point 4) (a : ℚ) (p : TernaryQuadratic.Aff 4)
    (data : DifferenceData (objective g) k s a p) (sb : ∀ i,|s i|≤(2:ℤ)^R)
    (cop : ∀ x : V 4,(∀ i,0≤x i) → 0≤value (CubicShiftedJets.part 3 g) x)
    (reg : Regular (CubicScalarFacetBarrier.modified g (row g s) j)) (x : Point 4) (hx : Hit g x) :
    ∃ y,Hit g y ∧ ∃ i,y i≤(2:ℤ)^clipWidth S R := by
  obtain ⟨y,hit,_,small⟩ := above_cost g S R m k j s a p data sb cop reg x hx
  exact ⟨y,hit,small⟩

theorem slice (g : Input 4) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S) (core : Core g S)
    (bad : ¬CubicScalarResidual.Favorable g S) (x : Point 4) (hx : Hit g x) :
    ∃ y,Hit g y ∧ ∃ i,y i≤(2:ℤ)^width S := by
  obtain ⟨d,⟨box,j,one⟩,z,gr,q⟩ := core.1.2.2.2.2.2.2
  have cop := core.1.2.2.2.2.1
  have hd : d∈locus (test g j) := ⟨box,(CubicCriticalQuartic.zero _ _ _ (cop d box.1)).mpr ⟨z,gr,q,one⟩⟩
  obtain ⟨k,s,a,p,dz,pos,sb,data,_,nz⟩ := CubicScalarResidual.coupled g S m core bad j d hd
  let R := CubicRadicalHeight.rayBits S
  have ne : val (row g s) d≠0 := by rw [sign g k s a p data d dz]; exact neg_ne_zero.mpr nz
  rcases lt_or_gt_of_ne ne with down|up
  · obtain ⟨y,hy,b⟩ := falling g S R m core j d hd k s a p data sb dz pos down
    exact ⟨y,hy,k,b.trans (pow_le_pow_right₀ (by decide) (by dsimp only [width,R]; omega))⟩
  · have reg := CubicScalarFacetBarrier.regular g S m core j d hd k dz pos _ up
    obtain ⟨y,hy,i,b⟩ := above g S R m k j s a p data sb cop reg x hx
    exact ⟨y,hy,i,b.trans (pow_le_pow_right₀ (by decide) (by dsimp only [width,R]; omega))⟩
end CubicCoupledFacetWidth
