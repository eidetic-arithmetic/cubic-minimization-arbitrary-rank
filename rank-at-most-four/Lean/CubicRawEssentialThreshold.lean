import CubicEssentialCellDescent

set_option exponentiation.threshold 512
namespace CubicRawEssentialThreshold
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction RationalProjection OneRecessionDirection
open CubicSmallFeasibleCells CubicRawWitnessBudget CubicRawRegularThreshold CubicOccupiedSlab CubicEssentialCellDescent
open CubicBitThreshold CubicRawBitInput CubicSignedGates
variable {n : ℕ}

def width (A : List (Inequality n)) (f : Objective n) (t : ℚ) := cap 4 (inputBits A f t) (widthFor A f t)

theorem polynomial_width (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4) :
    width A f t≤(4*coefficient^5)*(inputBits A f t+6)^2 := by
  let L := inputBits A f t
  let W := widthFor A f t
  have short : W≤3*(L+6)^2 := width_polynomial A f t r
  have h : L+10≤(L+6)^2 := by nlinarith
  have s := Nat.mul_le_mul_left (coefficient^5) (by omega : L+W+10≤4*(L+6)^2)
  exact s.trans_eq (by ring)

def Accepted (A : List (Inequality n)) (f : Objective n) (t : ℚ) :=
  ∃ x : Point n,let B := width A f t
    (∀ i,(x i).natAbs<2^B) ∧ (run f A x t B).1=true ∧ witnessBits (fun i => encode B (x i))=2*n*B ∧
      (run f A x t B).2≤(inputBits A f t+6)*localBudget (inputBits A f t+6) B

/-- The remaining polynomial-bit cells all have full essential leading dimension.
Ternary residuals are geometrically reducible. Quaternary residuals are absolutely
irreducible and have only scalar-normal exact contacts on coordinate facets. -/
theorem reduction_ternary (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4) :
    (∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t) ↔
    Accepted A f t ∨ RemainingWithin (min 3 (rank A)) A f t (width A f t) := by
  let B := width A f t
  have large : inputBits A f t≤B := by
    have p : 0 < coefficient^5 := pow_pos (by unfold coefficient; omega) _
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ p))
  constructor
  · intro yes
    obtain ⟨c,w,anc,d,ct,ab,rb,hit⟩ := (threshold_chart A f t).mp yes
    have fit : Fits A c (widthFor A f t) := by
      refine ⟨anc,d,?_,?_⟩
      · intro i; rw [←Int.natCast_natAbs]; exact_mod_cast (value_fits A f t (ab i)).le
      · intro j i; apply (rb _ (List.get_mem _ _) i).trans (pow_le_pow_right₀ (by decide) _); unfold widthFor; omega
    rw [pullback_eval] at hit
    rcases cell_ternary (rank A) A f t 4 c ct (ct.trans r) (ct.trans r) _ fit w hit with ⟨x,p,low,sz⟩|res
    · have g := gates A f t x _ r large sz
      exact Or.inl ⟨x,sz,g.1.mpr ⟨p,low⟩,encode_length _ _ sz,g.2⟩
    · exact Or.inr res
  · rintro (⟨x,sz,pass,_⟩|⟨c,W,w,_,_,fit,hit,_⟩)
    · exact ⟨x,(gates A f t x _ r large sz).1.mp pass⟩
    · exact ⟨_,CubicCellBitBounds.chart_feasible _ _ fit.1 fit.2.1 w,hit⟩

theorem reduction_within (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4) :
    (∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t) ↔
    Accepted A f t ∨ RemainingWithin (rank A) A f t (width A f t) := by
  constructor
  · intro yes
    rcases (reduction_ternary A f t r).mp yes with h|⟨b,W,w,dim,rest⟩
    · exact Or.inl h
    · exact Or.inr ⟨b,W,w,dim.trans (min_le_right ..),rest⟩
  · rintro (h|⟨b,W,w,_,_,fit,hit,_⟩)
    · exact (reduction_ternary A f t r).mpr (Or.inl h)
    · exact ⟨_,CubicCellBitBounds.chart_feasible _ _ fit.1 fit.2.1 w,hit⟩

theorem reduction (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4) :
    (∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t) ↔
    Accepted A f t ∨ Remaining A f t (width A f t) := by
  constructor
  · intro yes
    rcases (reduction_within A f t r).mp yes with h|⟨b,W,w,_,rest⟩
    · exact Or.inl h
    · exact Or.inr ⟨b,W,w,rest⟩
  · rintro (h|⟨b,W,w,_,fit,hit,_⟩)
    · exact (reduction_within A f t r).mpr (Or.inl h)
    · exact ⟨_,CubicCellBitBounds.chart_feasible _ _ fit.1 fit.2.1 w,hit⟩
end CubicRawEssentialThreshold
