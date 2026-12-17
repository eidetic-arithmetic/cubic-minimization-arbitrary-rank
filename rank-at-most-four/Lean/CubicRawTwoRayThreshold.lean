import CubicTwoRayThreshold

namespace CubicRawTwoRayThreshold
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction RationalProjection OneRecessionDirection
open CubicSmallFeasibleCells CubicIntegerJets CubicIntegralChart CubicRawWitnessBudget CubicRawRegularThreshold
open CubicQuadraticThreshold CubicBitThreshold CubicSignedGates CubicCompactInequality CubicRawBitInput CubicOccupiedSlab
variable {n : ℕ}

def coefficient := CubicTwoRayThreshold.width 1
def pointWidth (L W : ℕ) := W+coefficient*(sizeBound L W+2)+4

/-- Applies to a cell produced by a previous dimension drop in any ambient
polyhedron, with its own anchor and generator bit width. -/
theorem on_cell (A : List (Inequality n)) (f : Objective n) (t : ℚ) (c : Cell n) (W : ℕ)
    (h : c.rays.length≤2) (s : Fits A c W) (w : Fin c.rays.length → ℕ) (hit : evaluate f (param c.anchor c.rays w)≤t) :
    ∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t ∧ ∀ i,(x i).natAbs<2^pointWidth (inputBits A f t) W := by
  obtain ⟨a,d,ab,rb⟩ := s
  let g := chart c f t
  let S := sizeBound (inputBits A f t) W+1
  have parts := CubicRawBoundedThreshold.parts g (real (intPoint w))
  have m := mass_bits A f t c W (by omega) ab rb
  have size : CubicPolarChart.mass g≤(2:ℤ)^S := by rw [parts.2,pow_succ]; linarith only [m.1,m.2]
  have spec (u : Fin c.rays.length → ℕ) : value g (real (intPoint u))≤0 ↔ evaluate f (param c.anchor c.rays u)≤t := by
    rw [(CubicRawBoundedThreshold.parts g _).1]; simpa only [real,intPoint,Int.cast_natCast] using cell_iff c f t u
  obtain ⟨y,hy,small⟩ := CubicTwoRayThreshold.small_point _ h g S size (intPoint w) ⟨fun i => Int.natCast_nonneg _,(spec w).mpr hit⟩
  let u := fun i => (y i).toNat
  have eq : intPoint u=y := funext (fun i => Int.toNat_of_nonneg (hy.1 i))
  refine ⟨_,CubicCellBitBounds.chart_feasible _ _ a d u,(spec u).mp (by rw [eq]; exact hy.2),?_⟩
  exact lifted c W (coefficient*(S+1)) ab rb (by omega) u (fun i => (Int.toNat_of_nonneg (hy.1 i)).trans_le
    ((small i).trans (pow_le_pow_right₀ (by decide) (CubicTwoRayThreshold.width_linear S))))

def width (A : List (Inequality n)) (f : Objective n) (t : ℚ) := pointWidth (inputBits A f t) (widthFor A f t)

theorem polynomial_width (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4) :
    width A f t≤(20*coefficient+7)*(inputBits A f t+6)^2 := by
  let W := widthFor A f t
  let L := inputBits A f t
  let T := (L+6)^2
  have w : W≤3*T := width_polynomial A f t r
  have one : 1≤T := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega : L+6≠0))
  have l : L≤T := by dsimp [T]; nlinarith
  have e := Nat.mul_le_mul_left coefficient (by omega : 2*L+3*W+7+2≤20*T)
  change W+coefficient*(2*L+3*W+7+2)+4≤(20*coefficient+7)*T
  nlinarith only [e,w,one]

theorem threshold (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤2) :
    (∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t) ↔ ∃ x : Point n,let B := width A f t
      (∀ i,(x i).natAbs<2^B) ∧ (run f A x t B).1=true ∧ witnessBits (fun i => encode B (x i))=2*n*B ∧
        (run f A x t B).2≤(inputBits A f t+6)*localBudget (inputBits A f t+6) B := by
  have a : inputBits A f t≤widthFor A f t := by unfold widthFor; omega
  have big : inputBits A f t≤width A f t := a.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have r4 : rank A≤4 := by omega
  constructor
  · intro yes
    obtain ⟨c,w,anc,d,ct,ab,rb,hit⟩ := (threshold_chart A f t).mp yes
    have s : Fits A c (widthFor A f t) := by
      refine ⟨anc,d,?_,?_⟩
      · intro i; rw [←Int.natCast_natAbs]; exact_mod_cast (value_fits A f t (ab i)).le
      · intro j i; apply (rb _ (List.get_mem _ _) i).trans (pow_le_pow_right₀ (by decide) _); unfold widthFor; omega
    rw [pullback_eval] at hit
    obtain ⟨x,px,val,fit⟩ := on_cell A f t c _ (ct.trans r) s w hit
    have g := gates A f t x _ r4 big fit
    exact ⟨x,fit,g.1.mpr ⟨px,val⟩,encode_length _ _ fit,g.2⟩
  · rintro ⟨x,h,accept,_⟩; exact ⟨x,(gates A f t x _ r4 big h).1.mp accept⟩

end CubicRawTwoRayThreshold
