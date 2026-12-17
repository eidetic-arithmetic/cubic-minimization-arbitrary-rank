import CubicRealSublevel
import CubicRawRegularThreshold

namespace CubicRawBoundedThreshold
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction RationalProjection OneRecessionDirection
open CubicSmallFeasibleCells CubicRawWitnessBudget CubicRawRayWitness CubicIntegerJets
open CubicChartWitness CubicDeformedBox CubicMomentRows CubicIntegralChart
open CubicRawBitInput CubicBitThreshold CubicSignedGates CubicRawRegularThreshold
open CubicRealSublevel CubicCompactInequality
variable {n : ℕ}

theorem parts (g : Input n) (x : V n) : value g x=eval (high g) x+eval (low g) x ∧
    CubicPolarChart.mass g=weight (high g)+weight (low g) := by
  induction g with
  | nil => simp [value,eval,sparse,high,low,CubicPolarChart.mass,weight]
  | cons t g ih =>
    by_cases h : degree (exponent t.2)=3 <;>
      simp [value,eval,sparse,high,low,CubicPolarChart.mass,weight,h,List.filter_cons] at * <;> constructor <;> linarith only [ih.1,ih.2]

def widthBound (P : List (Inequality n)) (f : Objective n) (t : ℚ) :=
  let L := inputBits P f t
  let W := widthFor P f t
  max (width P f t) (W+bitWidth (sizeBound L W+1)+4)

/-- A single input-computable bit width works for regular and bounded
charts. The absolute determinant dimension is independent of ambient n. -/
theorem polynomial_width (P : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank P≤4) :
    widthBound P f t≤(dimensionBound+10^11)^2*(inputBits P f t+6)^2 := by
  let L := inputBits P f t
  let T := (L+6)^2
  have wide := CubicRawRegularThreshold.polynomial_width P f t r
  have base := width_polynomial P f t r
  let D := dimensionBound
  have dl : 1≤D := by decide
  have Lsmall : L≤T := by dsimp [T]; nlinarith
  have t1 : 1≤T := by dsimp [T]; nlinarith
  change width P f t≤10^11*T at wide
  change widthFor P f t≤3*T at base
  change max _ _ ≤ (D+10^11)^2*T
  apply max_le
  · apply wide.trans; exact Nat.mul_le_mul_right _ (by nlinarith)
  · change widthFor P f t+(D*(D+2*(2*L+3*widthFor P f t+7+1)+19)+1)+4≤_
    have prod := Nat.mul_le_mul_left (2*D) (Nat.add_le_add (Nat.mul_le_mul_left 2 Lsmall) (Nat.mul_le_mul_left 3 base))
    nlinarith only [prod,base,t1,Nat.mul_le_mul_left (D*D+35*D+5) t1]

def PointAccepted (P : List (Inequality n)) (f : Objective n) (t : ℚ) : Prop :=
  ∃ x : Point n,let B := widthBound P f t
    (∀ i,(x i).natAbs<2^B) ∧ (run f P x t B).1=true ∧ witnessBits (fun i => encode B (x i))=2*n*B ∧
      (run f P x t B).2≤(inputBits P f t+6)*localBudget (inputBits P f t+6) B

private theorem ample (P : List (Inequality n)) (f : Objective n) (t : ℚ) :
    inputBits P f t≤width P f t := by
  have base : inputBits P f t≤widthFor P f t := by unfold widthFor; omega
  exact base.trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem pass (P : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank P≤4) (x : Point n)
    (ok : inPoly P (rational x) ∧ evaluate f x≤t) (size : ∀ i,(x i).natAbs<2^widthBound P f t) :
    PointAccepted P f t := by
  have big : inputBits P f t≤widthBound P f t := (ample P f t).trans (le_max_left (width P f t) _)
  have gate := gates P f t x (widthBound P f t) r big size
  exact ⟨x,size,gate.1.mpr ok,encode_length _ _ size,gate.2⟩

theorem bounded_cell (P : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank P≤4)
    (c : Cell n) (s : ShortCell P f t c) (w : Fin c.rays.length → ℕ) (hit : evaluate f (param c.anchor c.rays w)≤t)
    (compactSublevel : Bounded (chart c f t)) : PointAccepted P f t := by
  obtain ⟨a,d,h,ab,rb⟩ := s
  have R := h.trans r
  let x : V c.rays.length := fun i => (w i:ℝ)
  let g := chart c f t
  let S := sizeBound (inputBits P f t) (widthFor P f t)
  have split := parts g x
  have m := mass_bits P f t c _ R ab rb
  have strength : CubicPolarChart.mass g≤(2:ℤ)^(S+1) := by
    rw [split.2,pow_succ]; linarith only [m.1,m.2]
  have lo : value g x≤0 := split.1.trans_le ((cell_iff c f t w).mpr hit)
  have b := bounded_bits g R _ strength compactSublevel x (fun i => Nat.cast_nonneg _) lo
  apply pass P f t r _ ⟨CubicCellBitBounds.chart_feasible _ _ a d w,hit⟩
  have castPow (a e : ℕ) (h : (a:ℝ)≤(2:ℝ)^e) : (a:ℤ)≤(2:ℤ)^e := by exact_mod_cast h
  have lift := lifted c _ (bitWidth (S+1)) ab rb R w (fun i => castPow (w i) (bitWidth (S+1)) (b i))
  exact fun i => (lift i).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right ..))

/-- Every residual short chart now has an unbounded *real threshold
sublevel*, as well as a copositive leading form vanishing on its shell. -/
theorem raw_dichotomy (P : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank P≤4)
    (yes : ∃ x : Point n,inPoly P (rational x) ∧ evaluate f x≤t) :
    PointAccepted P f t ∨ ∃ (c : Cell n) (w : Fin c.rays.length → ℕ),
      ShortCell P f t c ∧ evaluate f (param c.anchor c.rays w)≤t ∧
      (∀ x∈box c.rays.length,0≤eval (high (chart c f t)) x) ∧
      (∃ x,Shell x ∧ eval (high (chart c f t)) x=0) ∧ ¬Bounded (chart c f t) := by
  classical
  rcases CubicRawRegularThreshold.raw_dichotomy P f t r yes with ⟨x,fit,accept,_⟩|⟨c,w,s,hit,nn,z⟩
  · exact Or.inl (pass P f t r x ((gates _ _ _ x _ r (ample P f t) fit).1.mp accept)
      (fun i => (fit i).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left ..))))
  by_cases b : Bounded (chart c f t)
  · exact Or.inl (bounded_cell P f t r c s w hit b)
  · exact Or.inr ⟨c,w,s,hit,nn,z,b⟩

end CubicRawBoundedThreshold
