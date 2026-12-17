import CubicCriticalCellDescent

namespace CubicRawCriticalLocus
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction RationalProjection OneRecessionDirection
open CubicSmallFeasibleCells CubicRawWitnessBudget CubicRawRegularThreshold CubicOccupiedSlab CubicCriticalCellDescent
open CubicBitThreshold CubicRawBitInput CubicSignedGates
variable {n : ℕ}

def width (J : ℕ) (A : List (Inequality n)) (f : Objective n) (t : ℚ) := cap 4 J (inputBits A f t) (widthFor A f t)

theorem polynomial_width (J : ℕ) (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4) :
    width J A f t≤(4*factor J^5)*(inputBits A f t+6)^2 := by
  let L := inputBits A f t
  let W := widthFor A f t
  have short : W≤3*(L+6)^2 := width_polynomial A f t r
  have h : L+6≤(L+6)^2 := by nlinarith
  have s := Nat.mul_le_mul_left (factor J^5) (by omega : L+W+6≤4*(L+6)^2)
  exact s.trans_eq (by ring)

def Accepted (J : ℕ) (A : List (Inequality n)) (f : Objective n) (t : ℚ) :=
  ∃ x : Point n,let B := width J A f t
    (∀ i,(x i).natAbs<2^B) ∧ (run f A x t B).1=true ∧ witnessBits (fun i => encode B (x i))=2*n*B ∧
      (run f A x t B).2≤(inputBits A f t+6)*localBudget (inputBits A f t+6) B

/-- The alternative to a short raw point is an occupied three- or four-ray
cell with exact quadratic contact, where the quadratic part is nonnegative
on every leading zero. The direction-width multiplier J is arbitrary. -/
theorem reduction (J : ℕ) (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4) :
    (∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t) ↔
    Accepted J A f t ∨ Residual A f t J (width J A f t) := by
  let B := width J A f t
  have large : inputBits A f t≤B := by
    have p : 0 < factor J^5 := pow_pos (by unfold factor; omega) _
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ p))
  constructor
  · intro yes
    obtain ⟨c,w,anc,d,ct,ab,rb,hit⟩ := (threshold_chart A f t).mp yes
    have fit : Fits A c (widthFor A f t) := by
      refine ⟨anc,d,?_,?_⟩
      · intro i; rw [←Int.natCast_natAbs]; exact_mod_cast (value_fits A f t (ab i)).le
      · intro j i; apply (rb _ (List.get_mem _ _) i).trans (pow_le_pow_right₀ (by decide) _); unfold widthFor; omega
    rw [pullback_eval] at hit
    rcases cell A f t J 4 c (ct.trans r) (ct.trans r) _ fit w hit with ⟨x,p,low,sz⟩|res
    · have g := gates A f t x _ r large sz
      exact Or.inl ⟨x,sz,g.1.mpr ⟨p,low⟩,encode_length _ _ sz,g.2⟩
    · exact Or.inr res
  · rintro (⟨x,sz,pass,_⟩|⟨c,W,w,_,fit,hit,_⟩)
    · exact ⟨x,(gates A f t x _ r large sz).1.mp pass⟩
    · exact ⟨_,CubicCellBitBounds.chart_feasible _ _ fit.1 fit.2.1 w,hit⟩

end CubicRawCriticalLocus
