import CubicCoupledFacetWidth
import CubicLevelCellDescent
set_option exponentiation.threshold 512
namespace CubicEssentialCellDescent
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction RationalProjection OneRecessionDirection
open CubicIntegerJets CubicIntegralChart CubicRawWitnessBudget CubicRawRegularThreshold CubicOccupiedSlab
open CubicQuadraticThreshold CubicCompactInequality CubicThresholdSlices CubicExactCriticalChart
open CubicCriticalCellDescent CubicEssentialContact
variable {n : ℕ}
abbrev J := CubicShortConeDirection.multiplier
def side (S : ℕ) := nextWidth J S+CubicScalarSlabHeight.width S
def coefficient := 4*(factor J+100*CubicInteriorShortSlice.sliceBits 1+1000000+10^400)
def cap (k L W : ℕ) := coefficient^(k+1)*(L+W+10)

theorem bounds (L W : ℕ) : let S := sizeBound L W+1
    L+(W+side S+4)+10≤coefficient*(L+W+10) ∧
    L+CubicInteriorCellDescent.width L W+10≤coefficient*(L+W+10) ∧
    L+(W+CubicShortSliceCells.width (CubicRadicalSlab.sliceBits S)+3)+10≤coefficient*(L+W+10) := by
  let S := sizeBound L W+1
  let u := L+W+10
  have h := CubicCriticalCellDescent.budget J L W
  have g := CubicInteriorCellDescent.linear L W
  have x : L+W+6≤u := by dsimp [u]; omega
  have h1 := (h.trans (Nat.mul_le_mul_left (factor J) x))
  have q : L+10≤u := by dsimp [u]; omega
  have k : W≤u := by dsimp [u]; omega
  have low : 4≤u := by dsimp [u]; omega
  have slab : CubicScalarSlabHeight.width S≤999000*u := by
    unfold CubicScalarSlabHeight.width CubicScalarJetHeight.fieldBits CubicAffineDifferenceHeight.bits CubicRadicalHeight.rayBits
    dsimp only [S,u,sizeBound]; omega
  have z : CubicShortSliceCells.width (CubicRadicalSlab.sliceBits S)≤999000*u := by
    unfold CubicShortSliceCells.width CubicRadicalSlab.sliceBits CubicAffineDifferenceHeight.bits CubicRadicalHeight.rayBits
    dsimp only [S,u,sizeBound]; omega
  change L+(W+side S+4)+10≤coefficient*u ∧
    L+CubicInteriorCellDescent.width L W+10≤coefficient*u ∧
    L+(W+CubicShortSliceCells.width (CubicRadicalSlab.sliceBits S)+3)+10≤coefficient*u
  change L+(W+nextWidth J S+4)+6≤factor J*u at h1
  change CubicInteriorCellDescent.width L W≤(100*CubicInteriorShortSlice.sliceBits 1+100)*u at g
  simp only [side,coefficient,Nat.mul_assoc,Nat.add_mul] at g ⊢
  constructor
  · omega
  constructor <;> omega

def Remaining (A : List (Inequality n)) (f : Objective n) (t : ℚ) (B : ℕ) := ∃ (c : Cell n) (W : ℕ) (u : Fin c.rays.length → ℕ),
  W≤B ∧ Fits A c W ∧ evaluate f (param c.anchor c.rays u)≤t ∧ Core (chart c f t) (sizeBound (inputBits A f t) W+1) ∧ ¬CubicScalarResidual.Favorable (chart c f t) (sizeBound (inputBits A f t) W+1)

theorem widen {A : List (Inequality n)} {f : Objective n} {t : ℚ} {a b : ℕ} (p : a≤b) :
    PointAt A f t a ∨ Remaining A f t a → PointAt A f t b ∨ Remaining A f t b := by
  rintro (⟨x,fe,c,h⟩|⟨b,W,u,h,fit,hit,ex⟩)
  · exact Or.inl ⟨x,fe,c,fun i => (h i).trans_le (Nat.pow_le_pow_right (by decide) p)⟩
  · exact Or.inr ⟨b,W,u,h.trans p,fit,hit,ex⟩

def RemainingWithin (d : ℕ) (A : List (Inequality n)) (f : Objective n) (t : ℚ) (B : ℕ) := ∃ (c : Cell n) (W : ℕ) (u : Fin c.rays.length → ℕ),
  c.rays.length≤d ∧ W≤B ∧ Fits A c W ∧ evaluate f (param c.anchor c.rays u)≤t ∧ Core (chart c f t) (sizeBound (inputBits A f t) W+1) ∧ ¬CubicScalarResidual.Favorable (chart c f t) (sizeBound (inputBits A f t) W+1)

theorem coupled_budget (L W : ℕ) : L+(W+CubicCoupledFacetWidth.width (sizeBound L W+1)+1)+10≤coefficient*(L+W+10) := by
  have big : L+(W+CubicCoupledFacetWidth.width (sizeBound L W+1)+1)+10≤10^400*(L+W+10) := by
    dsimp only [CubicCoupledFacetWidth.width,CubicCoupledFacetWidth.clipWidth,
      CubicScalarSlopeLevel.exponent,CubicContactRowGap.bits,CubicPinnedQuartics.denBits,
      CubicRadicalHeight.rayBits,CubicScalarJetHeight.fieldBits,CubicAffineDifferenceHeight.bits,
      CubicTranslatedSublevel.pointBits,CubicTranslatedSublevel.interiorBits,CubicTranslatedSublevel.sides,
      CubicZeroFaceGap.shiftBits,CubicRealSublevel.bitWidth,CubicRealSublevel.dimensionBound,sizeBound]
    omega
  exact big.trans (Nat.mul_le_mul_right _ (by unfold coefficient; omega))

private theorem coupled_dim {r : ℕ} (eq : r=4) (g : Input r) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S)
    (core : Core g S) (bad : ¬CubicScalarResidual.Favorable g S) (x : Point r) (hx : Hit g x) :
    ∃ y,Hit g y ∧ ∃ i,y i≤(2:ℤ)^CubicCoupledFacetWidth.width S := by
  subst r; exact CubicCoupledFacetWidth.slice g S m core bad x hx

theorem cell_ternary (d : ℕ) (A : List (Inequality n)) (f : Objective n) (t : ℚ) (k : ℕ) (c : Cell n)
    (dim : c.rays.length≤d) (count : c.rays.length≤k) (r : c.rays.length≤4) (W : ℕ) (fit : Fits A c W)
    (w : Fin c.rays.length → ℕ) (hit : evaluate f (param c.anchor c.rays w)≤t) :
    PointAt A f t (cap k (inputBits A f t) W) ∨ RemainingWithin (min 3 d) A f t (cap k (inputBits A f t) W) := by
  let L := inputBits A f t
  let S := sizeBound L W+1
  let B := side S
  let g := chart c f t
  have ⟨base,interior,radical⟩ := bounds L W
  have pos : 0<coefficient := by unfold coefficient; omega
  have grow : coefficient*(L+W+10)≤cap k L W := by
    have u := Nat.pow_le_pow_right pos (show 1≤k+1 by omega)
    rw [pow_one] at u; exact Nat.mul_le_mul_right _ u
  have wBig : W+B+4≤cap k L W := by change L+(W+B+4)+10≤_ at base; omega
  have descend (b : Cell n) (U : ℕ) (v : Fin b.rays.length → ℕ) (less : b.rays.length<c.rays.length)
      (fb : Fits A b U) (hb : evaluate f (param b.anchor b.rays v)≤t) (ub : L+U+10≤coefficient*(L+W+10)) :
      PointAt A f t (cap k L W) ∨ RemainingWithin (min 3 d) A f t (cap k L W) := by
    cases k with
    | zero => omega
    | succ k =>
      have budget : cap k L U≤cap (k+1) L W := by
        unfold cap; rw [pow_succ coefficient (k+1),Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ub
      rcases cell_ternary d A f t k b (by omega) (by omega) (by omega) U fb v hb with ⟨x,fe,c,h⟩|⟨b,T,u,dim,h,fit,hit,ex⟩
      · exact Or.inl ⟨x,fe,c,fun i => (h i).trans_le (Nat.pow_le_pow_right (by decide) budget)⟩
      · exact Or.inr ⟨b,T,u,dim,h.trans budget,fit,hit,ex⟩
  have s := mass_bits A f t c W r fit.2.2.1 fit.2.2.2
  have size : CubicPolarChart.mass g≤(2:ℤ)^S := by
    rw [(CubicRawBoundedThreshold.parts g 0).2,pow_succ]; linarith only [s.1,s.2]
  have spec (u : Fin c.rays.length → ℕ) : value g (real (intPoint u))≤0 ↔ evaluate f (param c.anchor c.rays u)≤t := by
    rw [(CubicRawBoundedThreshold.parts g _).1]; simpa only [real,intPoint,Int.cast_natCast] using cell_iff c f t u
  rcases CubicScalarResidual.step g r S size (intPoint w)
    ⟨fun _ => Int.natCast_nonneg _,(spec w).mpr hit⟩ with ⟨y,hy,sm⟩|⟨ex,unfavorable⟩
  · let u := fun i => (y i).toNat
    have eq : intPoint u=y := funext (fun i => Int.toNat_of_nonneg (hy.1 i))
    have good := (spec u).mp (eq ▸ hy.2)
    rcases sm with all|⟨i,small⟩
    · have lift := lifted c W B fit.2.2.1 fit.2.2.2 r u (fun i => (Int.toNat_of_nonneg (hy.1 i)).trans_le (all i))
      exact Or.inl ⟨_,CubicCellBitBounds.chart_feasible _ _ fit.1 fit.2.1 u,good,
        fun i => (lift i).trans_le (Nat.pow_le_pow_right (by decide) wBig)⟩
    · obtain ⟨b,v,len,fb,eq⟩ := delete A c W B fit u i ((Int.toNat_of_nonneg (hy.1 i)).trans_le small)
      exact descend b _ v (by omega) fb (eq ▸ good) (by change L+(W+B+4)+10≤_ at base; omega)
  · rcases classify g S size ex with rad|⟨four,inside⟩|core
    · have existsRad : ∃ v : Point c.rays.length,v≠0 ∧ CubicRadicalKernel.InKernel (objective g) (rational v) := Classical.not_not.mp rad
      obtain ⟨a,h,y,nz,ab,hb,py,cost⟩ := CubicRadicalSlab.slice g r S size existsRad ex.2.2.2.1 _ (fun i => Int.natCast_nonneg (w i))
      obtain ⟨b,v,lt,fb,hb⟩ := CubicLevelCellDescent.lift A f t c r W fit w hit _ a h y nz ab hb py cost
      exact descend b _ v lt fb hb radical
    · obtain ⟨b,v,len,fb,hb⟩ := CubicInteriorCellDescent.cell A f t c four W fit w hit ex inside
      exact descend b _ v (by omega) fb hb interior
    · by_cases four : c.rays.length=4
      · obtain ⟨y,hy,i,small⟩ := coupled_dim four g S size core unfavorable (intPoint w) ⟨fun _ => Int.natCast_nonneg _,(spec w).mpr hit⟩
        let u := fun i => (y i).toNat
        have ey : intPoint u=y := funext (fun i => Int.toNat_of_nonneg (hy.1 i))
        have good := (spec u).mp (ey ▸ hy.2)
        obtain ⟨b,v,len,fb,eq⟩ := delete A c W (CubicCoupledFacetWidth.width S) fit u i ((Int.toNat_of_nonneg (hy.1 i)).trans_le small)
        exact descend b _ v (by omega) fb (eq ▸ good) (coupled_budget L W)
      · exact Or.inr ⟨c,W,w,by omega,(by omega : W≤cap k L W),fit,hit,core,unfavorable⟩
termination_by k

theorem cell_within (d : ℕ) (A : List (Inequality n)) (f : Objective n) (t : ℚ) (k : ℕ) (c : Cell n)
    (dim : c.rays.length≤d) (count : c.rays.length≤k) (r : c.rays.length≤4) (W : ℕ) (fit : Fits A c W)
    (w : Fin c.rays.length → ℕ) (hit : evaluate f (param c.anchor c.rays w)≤t) :
    PointAt A f t (cap k (inputBits A f t) W) ∨ RemainingWithin d A f t (cap k (inputBits A f t) W) := by
  rcases cell_ternary d A f t k c dim count r W fit w hit with h|⟨b,T,u,dim,rest⟩
  · exact Or.inl h
  · exact Or.inr ⟨b,T,u,dim.trans (min_le_right ..),rest⟩
theorem cell (A : List (Inequality n)) (f : Objective n) (t : ℚ) (k : ℕ) (c : Cell n)
    (count : c.rays.length≤k) (r : c.rays.length≤4) (W : ℕ) (fit : Fits A c W)
    (w : Fin c.rays.length → ℕ) (hit : evaluate f (param c.anchor c.rays w)≤t) :
    PointAt A f t (cap k (inputBits A f t) W) ∨ Remaining A f t (cap k (inputBits A f t) W) := by
  rcases cell_within 4 A f t k c r count r W fit w hit with h|⟨b,U,u,_,rest⟩
  · exact Or.inl h
  · exact Or.inr ⟨b,U,u,rest⟩
end CubicEssentialCellDescent
