import CubicExactCriticalChart

namespace CubicCriticalCellDescent
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction RationalProjection OneRecessionDirection
open CubicIntegerJets CubicIntegralChart CubicRawWitnessBudget CubicRawRegularThreshold CubicOccupiedSlab
open CubicQuadraticThreshold CubicCompactInequality CubicThresholdSlices CubicExactCriticalChart
variable {n : ℕ}

def nextWidth (J S : ℕ) := side S (J*(S+1))
def factor (J : ℕ) := 10*(nextWidth J 1+2)
def cap (k J L W : ℕ) := factor J^(k+1)*(L+W+6)

theorem linear (J S : ℕ) : nextWidth J S≤nextWidth J 1*(S+1) := by
  simp only [nextWidth,side,CubicTwoRayThreshold.width,CubicTwoRayThreshold.sideWidth,CubicChartWitness.chartWidth,
    CubicBoxHeight.rankFourWidth,CubicTranslatedSublevel.pointBits,CubicTranslatedSublevel.sides,CubicTranslatedSublevel.interiorBits,
    CubicZeroFaceGap.shiftBits,CubicRealSublevel.bitWidth,CubicOrdinarySlabHeight.widthBits,
    CubicNegativeQuadraticHeight.bitWidth,CubicConcaveDirection.pointWidth,CubicConcaveDirection.originBits,
    witnessWidth,CubicBinaryCriticalHeight.rayBits]
  ring_nf; omega

theorem budget (J L W : ℕ) : let S := sizeBound L W+1
    L+(W+nextWidth J S+4)+6≤factor J*(L+W+6) := by
  let S := sizeBound L W+1
  let U := L+W+6
  let B := nextWidth J 1
  have le : S+1≤3*U := by dsimp [S,U,sizeBound]; omega
  have l := (linear J S).trans (Nat.mul_le_mul_left B le)
  change L+(W+nextWidth J S+4)+6≤(10*(B+2))*U
  have u : L+W+6=U := rfl
  nlinarith only [l,u,show 1≤U by dsimp [U]; omega,Nat.zero_le (B*U)]

def PointAt (A : List (Inequality n)) (f : Objective n) (t : ℚ) (B : ℕ) : Prop :=
  ∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t ∧ ∀ i,(x i).natAbs<2^B

def Residual (A : List (Inequality n)) (f : Objective n) (t : ℚ) (J B : ℕ) : Prop :=
  ∃ (c : Cell n) (W : ℕ) (w : Fin c.rays.length → ℕ),W≤B ∧ Fits A c W ∧ evaluate f (param c.anchor c.rays w)≤t ∧
    Exceptional (chart c f t) (J*(sizeBound (inputBits A f t) W+2))

theorem widen {A : List (Inequality n)} {f : Objective n} {t : ℚ} {J a b : ℕ} (le : a≤b) :
    PointAt A f t a ∨ Residual A f t J a → PointAt A f t b ∨ Residual A f t J b := by
  rintro (⟨x,p,h,sz⟩|⟨c,W,w,sz,p,h,exc⟩)
  · exact Or.inl ⟨x,p,h,fun i => (sz i).trans_le (Nat.pow_le_pow_right (by decide) le)⟩
  · exact Or.inr ⟨c,W,w,sz.trans le,p,h,exc⟩

theorem cell (A : List (Inequality n)) (f : Objective n) (t : ℚ) (J k : ℕ) (c : Cell n)
    (count : c.rays.length≤k) (r : c.rays.length≤4) (W : ℕ) (fit : Fits A c W)
    (w : Fin c.rays.length → ℕ) (hit : evaluate f (param c.anchor c.rays w)≤t) :
    PointAt A f t (cap k J (inputBits A f t) W) ∨ Residual A f t J (cap k J (inputBits A f t) W) := by
  let L := inputBits A f t
  let S := sizeBound L W+1
  let B := nextWidth J S
  let g := chart c f t
  have b := budget J L W
  change L+(W+B+4)+6≤factor J*(L+W+6) at b
  have grow : factor J*(L+W+6)≤cap k J L W := by
    have pow := Nat.pow_le_pow_right (by unfold factor; omega : 0 < factor J) (show 1≤k+1 by omega)
    rw [pow_one] at pow; exact Nat.mul_le_mul_right _ pow
  have wBig : W+B+4≤cap k J L W := by omega
  have s := mass_bits A f t c W r fit.2.2.1 fit.2.2.2
  have size : CubicPolarChart.mass g≤(2:ℤ)^S := by
    rw [(CubicRawBoundedThreshold.parts g 0).2,pow_succ]; linarith only [s.1,s.2]
  have spec (u : Fin c.rays.length → ℕ) : value g (real (intPoint u))≤0 ↔ evaluate f (param c.anchor c.rays u)≤t := by
    rw [(CubicRawBoundedThreshold.parts g _).1]; simpa only [real,intPoint,Int.cast_natCast] using cell_iff c f t u
  rcases reduction g r S (J*(S+1)) size (intPoint w) ⟨fun _ => Int.natCast_nonneg _,(spec w).mpr hit⟩ with ⟨y,hy,sm⟩|exc
  · let u := fun i => (y i).toNat
    have eq : intPoint u=y := funext (fun i => Int.toNat_of_nonneg (hy.1 i))
    have good := (spec u).mp (eq ▸ hy.2)
    rcases sm with all|⟨i,small⟩
    · left
      have lift := lifted c W B fit.2.2.1 fit.2.2.2 r u (fun i => (Int.toNat_of_nonneg (hy.1 i)).trans_le (all i))
      exact ⟨_,CubicCellBitBounds.chart_feasible _ _ fit.1 fit.2.1 u,good,fun i => (lift i).trans_le (Nat.pow_le_pow_right (by decide) wBig)⟩
    · obtain ⟨c',u',length,fit',equal⟩ := delete A c W B fit u i ((Int.toNat_of_nonneg (hy.1 i)).trans_le small)
      cases k with
      | zero => omega
      | succ a =>
        have sub := cell A f t J a c' (by omega) (by omega) _ fit' u' (equal ▸ good)
        apply widen _ sub
        unfold cap
        rw [pow_succ (factor J) (a+1),Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        change L+(W+B+1)+6≤factor J*(L+W+6); omega
  · right
    exact ⟨c,W,w,(by omega : W≤cap k J L W),fit,hit,exc⟩
termination_by k

end CubicCriticalCellDescent
