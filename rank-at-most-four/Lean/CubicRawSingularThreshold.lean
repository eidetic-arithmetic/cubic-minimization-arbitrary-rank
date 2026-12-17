import CubicTranslatedSublevel

namespace CubicRawSingularThreshold
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction RationalProjection OneRecessionDirection
open CubicIntegerJets CubicDeformedBox CubicMomentRows CubicIntegralChart CubicRawRegularThreshold
open CubicRawWitnessBudget CubicRawRayWitness CubicChartWitness CubicCompactInequality
open CubicOccupiedSlab CubicTranslatedSublevel CubicShiftedJets CubicBitThreshold CubicSignedGates CubicRawBitInput
variable {n : ℕ}

theorem leading (f : Input n) : sparse (part 3 f)=high f := by
  have d (m : Monomial n) : degree (exponent m)=deg m := by cases m <;> simp [exponent,deg,degree_add,degree_axis,show degree (0 : Exponent n)=0 by simp [degree]]
  induction f with
  | nil => rfl
  | cons t f ih =>
    by_cases h : deg t.2=3 <;> simp [part,sparse,high,List.filter_cons,h,d] at * <;> exact ih

theorem copositive (f : Input n) (c : ∀ u∈box n,0≤eval (high f) u) :
    ∀ x : V n,(∀ i,0≤x i) → 0≤value (part 3 f) x := by
  intro x hx
  let R := max 1 ‖x‖
  have rp : 0<R := zero_lt_one.trans_le (le_max_left ..)
  let u : V n := fun i => x i/R
  have cube : u∈box n := ⟨fun i => div_nonneg (hx i) rp.le,fun i => (div_le_one rp).mpr
    ((le_abs_self _).trans ((norm_le_pi_norm x i).trans (le_max_right ..)))⟩
  have back : (fun i => R*u i)=x := by funext i; dsimp [u]; field_simp
  have eq := CubicBoxHeight.scale_homogeneous (high f) 3 (degrees f).1 u R
  rw [back] at eq
  rw [value,leading,eq]; exact mul_nonneg (pow_nonneg rp.le 3) (c u cube)

def width (A : List (Inequality n)) (f : Objective n) (t : ℚ) :=
  let W := widthFor A f t
  let S := sizeBound (inputBits A f t) W+1
  max (max (CubicRawBoundedThreshold.widthBound A f t) (sliceWidth A f t)) (W+pointBits S+4)

def coefficient := (CubicRealSublevel.dimensionBound+10^11)^2+(2*36^8+40)^2+20*pointBits 1+10

theorem polynomial_width (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4) :
    width A f t≤coefficient*(inputBits A f t+6)^2 := by
  let L := inputBits A f t
  let T := (L+6)^2
  let U := (CubicRealSublevel.dimensionBound+10^11)^2
  let V := (2*36^8+40)^2
  let H := pointBits 1
  let W := widthFor A f t
  let S := sizeBound L W+1
  have a : CubicRawBoundedThreshold.widthBound A f t≤U*T := CubicRawBoundedThreshold.polynomial_width A f t r
  have b : sliceWidth A f t≤V*T := slice_polynomial A f t r
  have small : W≤3*T := width_polynomial A f t r
  have one : 1≤T := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega : L+6≠0))
  have Ls : L≤T := by dsimp [T]; nlinarith
  have Smax : S+1≤20*T := by dsimp only [S,sizeBound]; omega
  have sb := (widths_linear S).trans (Nat.mul_le_mul_left H Smax)
  change max (max _ _) _≤(U+V+20*H+10)*T
  apply max_le (max_le (a.trans (Nat.mul_le_mul_right _ (by omega))) (b.trans (Nat.mul_le_mul_right _ (by omega))))
  change W+pointBits S+4≤_
  nlinarith only [sb,small,one,Nat.zero_le (U*T),Nat.zero_le (V*T)]

def Checked (A : List (Inequality n)) (f : Objective n) (t : ℚ) : Prop :=
  ∃ x : Point n,let B := width A f t
    (∀ i,(x i).natAbs<2^B) ∧ (run f A x t B).1=true ∧ witnessBits (fun i => encode B (x i))=2*n*B ∧
      (run f A x t B).2≤(inputBits A f t+6)*localBudget (inputBits A f t+6) B

private theorem big (A : List (Inequality n)) (f : Objective n) (t : ℚ) :
    inputBits A f t≤CubicRawBoundedThreshold.widthBound A f t := by
  have a : inputBits A f t≤widthFor A f t := by unfold widthFor; omega
  unfold CubicRawBoundedThreshold.widthBound CubicRawRegularThreshold.width
  exact a.trans ((Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)).trans (le_max_left ..))

private theorem pass (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4) (x : Point n)
    (okay : inPoly A (rational x) ∧ evaluate f x≤t) (size : ∀ i,(x i).natAbs<2^width A f t) : Checked A f t := by
  have large : inputBits A f t≤width A f t := (big A f t).trans ((le_max_left ..).trans (le_max_left ..))
  have g := gates _ _ _ x _ r large size
  exact ⟨x,size,g.1.mpr okay,encode_length x _ size,g.2⟩

private theorem widen {A : List (Inequality n)} {c : Cell n} {u v : ℕ} (h : Fits A c u) (le : u≤v) : Fits A c v :=
  ⟨h.1,h.2.1,fun i => (h.2.2.1 i).trans (pow_le_pow_right₀ (by decide) le),
    fun j i => (h.2.2.2 j i).trans (pow_le_pow_right₀ (by decide) le)⟩

def Smaller (A : List (Inequality n)) (f : Objective n) (t : ℚ) (k : ℕ) : Prop :=
  ∃ (c : Cell n) (w : Fin c.rays.length → ℕ),c.rays.length<k ∧ Fits A c (width A f t) ∧ evaluate f (param c.anchor c.rays w)≤t

theorem regular_cell (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4)
    (c : Cell n) (s : ShortCell A f t c) (w : Fin c.rays.length → ℕ) (hit : evaluate f (param c.anchor c.rays w)≤t)
    (nonneg : ∀ u∈box c.rays.length,0≤eval (high (chart c f t)) u) (reg : Regular (chart c f t)) :
    Checked A f t ∨ Smaller A f t c.rays.length := by
  obtain ⟨a,d,count,ab,rb⟩ := s
  let W := widthFor A f t
  let g := chart c f t
  let x : V c.rays.length := fun i => (w i:ℝ)
  let S := sizeBound (inputBits A f t) W+1
  have rank' := count.trans r
  have m := mass_bits A f t c W rank' ab rb
  have split := CubicRawBoundedThreshold.parts g x
  have size : CubicPolarChart.mass g≤(2:ℤ)^S := by rw [split.2,pow_succ]; linarith only [m.1,m.2]
  have lo : value g x≤0 := split.1.trans_le ((cell_iff c f t w).mpr hit)
  have castPow (w b : ℕ) (h : (w:ℝ)≤(2:ℝ)^b) : (w:ℤ)≤(2:ℤ)^b := by exact_mod_cast h
  rcases local_reduction g rank' S size (copositive _ nonneg) reg x (fun i => Nat.cast_nonneg _) lo with full|⟨i,small⟩
  · left; apply pass A f t r _ ⟨CubicCellBitBounds.chart_feasible _ _ a d w,hit⟩
    have fit := lifted c W (pointBits S) ab rb rank' w (fun i => castPow _ _ (full i))
    exact fun i => (fit i).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  · right
    obtain ⟨b,v,ct,fit,same⟩ := delete A c W (sides S) ⟨a,d,ab,rb⟩ w i (castPow _ _ small)
    refine ⟨b,v,by omega,widen fit (_root_.le_trans ?_ (le_max_right ..)),same ▸ hit⟩
    change W+sides S+1≤W+pointBits S+4
    unfold pointBits; omega

theorem raw_reduction (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4)
    (yes : ∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t) :
    Checked A f t ∨ Smaller A f t 4 ∨
    ∃ (c : Cell n) (w : Fin c.rays.length → ℕ),c.rays.length=4 ∧ ShortCell A f t c ∧ evaluate f (param c.anchor c.rays w)≤t ∧
      (∀ u∈box c.rays.length,0≤eval (high (chart c f t)) u) ∧ ¬CubicRealSublevel.Bounded (chart c f t) ∧
      ¬Ordinary (chart c f t) ∧ ∃ v,Shell v ∧ value (part 3 (chart c f t)) v=0 ∧
        value (inward (chart c f t)) v=0 ∧ value (part 2 (chart c f t)) v≤0 := by
  classical
  rcases CubicOccupiedSlab.raw_reduction A f t r yes with ⟨x,sz,hit,_⟩|⟨c,w,k,fit,hit⟩|⟨c,w,k,s,hit,nn,_,unb,ord⟩
  · apply Or.inl (pass A f t r x ((gates _ _ _ x _ r (big A f t) sz).1.mp hit) _)
    exact fun i => (sz i).trans_le (Nat.pow_le_pow_right (by decide) ((le_max_left ..).trans (le_max_left ..)))
  · exact Or.inr (Or.inl ⟨c,w,by omega,widen fit ((le_max_right ..).trans (le_max_left ..)),hit⟩)
  by_cases reg : Regular (chart c f t)
  · rcases regular_cell A f t r c s w hit nn reg with checked|small
    · exact Or.inl checked
    · rw [k] at small; exact Or.inr (Or.inl small)
  · unfold Regular at reg; push_neg at reg
    exact Or.inr (Or.inr ⟨c,w,k,s,hit,nn,unb,ord,reg⟩)

end CubicRawSingularThreshold
