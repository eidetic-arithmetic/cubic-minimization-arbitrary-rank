import CubicIntegralChart

namespace CubicRawRegularThreshold
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction RationalProjection OneRecessionDirection
open CubicSmallFeasibleCells CubicRawWitnessBudget CubicRawRayWitness CubicIntegerJets
open CubicChartWitness CubicDeformedBox CubicMomentRows CubicIntegralChart
open CubicRawBitInput CubicBitThreshold CubicSignedGates
open scoped BigOperators
variable {n : ℕ}

def chart (c : Cell n) (f : Objective n) (t : ℚ) := input c (CubicClearInput.clear (shifted f t))
def sizeBound (L W : ℕ) := 2*L+3*W+7
def width (P : List (Inequality n)) (f : Objective n) (t : ℚ) :=
  let W := widthFor P f t
  W+chartWidth (sizeBound (inputBits P f t) W)+4

theorem polynomial_width (P : List (Inequality n)) (f : Objective n) (t : ℚ) (rank4 : rank P≤4) :
    width P f t≤10^11*(inputBits P f t+6)^2 := by
  have h := width_polynomial P f t rank4
  dsimp only [width,chartWidth,CubicBoxHeight.rankFourWidth,sizeBound]
  nlinarith only [h,Nat.zero_le (inputBits P f t),Nat.zero_le ((inputBits P f t)^2)]

/-- This is the exact threshold polynomial on the original cell, after
multiplication by one positive rational denominator. -/
theorem cell_iff (c : Cell n) (f : Objective n) (t : ℚ) (w : Fin c.rays.length → ℕ) :
    (eval (high (chart c f t)) (fun i => (w i:ℝ))+eval (low (chart c f t)) (fun i => (w i:ℝ))≤0) ↔
      evaluate f (param c.anchor c.rays w)≤t := by
  let z := intPoint w
  have e := split_eval (chart c f t) z
  simp only [z,intPoint,Int.cast_natCast] at e
  rw [e,←shifted_iff]
  have eq := correct_eval (chart c f t) z
  rw [show objective (chart c f t)=_ from represent c _,pullback_eval] at eq
  rw [←correct_eval] at eq
  have ee : evalZ (chart c f t) z=evalZ (CubicClearInput.clear (shifted f t)) (param c.anchor c.rays w) := by exact_mod_cast eq
  rw [←ee]; exact_mod_cast Iff.rfl

theorem mass_bits (P : List (Inequality n)) (f : Objective n) (t : ℚ) (c : Cell n) (W : ℕ)
    (r : c.rays.length≤4) (ac : ∀ i,|c.anchor i|≤(2:ℤ)^W) (rs : ∀ j i,|(c.rays.get j) i|≤(2:ℤ)^W) :
    let S := sizeBound (inputBits P f t) W
    weight (high (chart c f t))≤(2:ℤ)^S ∧ weight (low (chart c f t))≤(2:ℤ)^S := by
  let L := inputBits P f t
  let f' := CubicClearInput.clear (shifted f t)
  have sz := shifted_size P f t
  have cc : ∀ u∈f',|u.1|≤(2:ℤ)^L := fun u hu =>
    (CubicClearInput.coefficient_bound _ _ hu).trans (pow_le_pow_right₀ (by decide) sz.1)
  have bd := mass (chart c f t) _ (by positivity : (0:ℤ)≤2^(L+3*W)) (coefficient_bound c f' L W cc ac rs)
  have v := length_bound c f'
  have ln : f'.length ≤ 2^L := by rw [show f'.length=(shifted f t).length from CubicClearInput.cleared_length _]; exact sz.2.trans Nat.lt_two_pow_self.le
  have k : (c.rays.length+1)^3≤128 := (Nat.pow_le_pow_left (by omega : c.rays.length+1≤5) 3).trans (by decide)
  have lz : ((chart c f t).length:ℤ)≤(2:ℤ)^L*128 := by exact_mod_cast v.trans (Nat.mul_le_mul ln k)
  have cap : ((chart c f t).length:ℤ)*(2:ℤ)^(L+3*W)≤(2:ℤ)^sizeBound L W := by
    apply (mul_le_mul_of_nonneg_right lz (by positivity)).trans_eq
    rw [show sizeBound L W=(L+7)+(L+3*W) by dsimp [sizeBound]; omega]; simp [pow_add]
  exact ⟨bd.1.trans cap,bd.2.trans cap⟩

theorem lifted (c : Cell n) (W B : ℕ) (a : ∀ i,|c.anchor i|≤(2:ℤ)^W)
    (rs : ∀ j i,|(c.rays.get j) i|≤(2:ℤ)^W) (r : c.rays.length≤4)
    (w : Fin c.rays.length → ℕ) (wb : ∀ j,(w j:ℤ)≤(2:ℤ)^B) :
    ∀ i,(param c.anchor c.rays w i).natAbs < 2^(W+B+4) := by
  intro i; rw [param_sum]
  have row (j : Fin c.rays.length) : |(w j:ℤ)*c.rays.get j i|≤(2:ℤ)^B*2^W := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]; exact mul_le_mul (wb j) (rs j i) (abs_nonneg _) (by positivity)
  have sm := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => row j))
  have sum : |∑ j,(w j:ℤ)*c.rays.get j i|≤4*((2:ℤ)^B*2^W) := by
    apply sm.trans; simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast r) (by positivity)
  have powB : (2:ℤ)^W≤2^B*2^W := by simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=B)) (by positivity : (0:ℤ)≤2^W)
  have lt : |c.anchor i+∑ j,(w j:ℤ)*c.rays.get j i|<(2:ℤ)^(W+B+4) := by
    apply ((abs_add_le ..).trans (add_le_add (a i) sum)).trans_lt
    rw [pow_add,pow_add]; norm_num
    nlinarith only [powB,show (0:ℤ)<2^B*2^W by positivity]
  rw [←Int.natCast_natAbs] at lt
  exact_mod_cast lt

def ShortCell (P : List (Inequality n)) (f : Objective n) (t : ℚ) (c : Cell n) : Prop :=
  inPoly P (rational c.anchor) ∧ (∀ v∈c.rays,inRec P (rational v)) ∧ c.rays.length≤rank P ∧
  (∀ i,|c.anchor i|≤(2:ℤ)^widthFor P f t) ∧ (∀ j i,|(c.rays.get j) i|≤(2:ℤ)^widthFor P f t)

def Accepted (P : List (Inequality n)) (f : Objective n) (t : ℚ) : Prop :=
  ∃ x : Point n,let W := width P f t
    (∀ i,(x i).natAbs<2^W) ∧ (run f P x t W).1=true ∧ witnessBits (fun i => encode W (x i))=2*n*W ∧
      (run f P x t W).2≤(inputBits P f t+6)*localBudget (inputBits P f t+6) W

theorem accepted_on_cell (P : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank P≤4)
    (c : Cell n) (short : ShortCell P f t c) (w : Fin c.rays.length → ℕ) (hit : evaluate f (param c.anchor c.rays w)≤t)
    (sign : let p := high (chart c f t)
      (∃ x∈box c.rays.length,eval p x < 0) ∨ (∀ x,Shell x → 0 < eval p x)) :
    Accepted P f t := by
  obtain ⟨a,dirs,count,ab,rb⟩ := short
  have h := count.trans r
  let g := chart c f t
  let S := sizeBound (inputBits P f t) (widthFor P f t)
  have mass := mass_bits P f t c _ h ab rb
  obtain ⟨z,b,ok⟩ := regular_witness (high g) (low g) (degrees g).1 (degrees g).2 h S mass.1 mass.2 sign
    ⟨fun j => (w j:ℤ),fun _ => Int.natCast_nonneg _,by simpa using (cell_iff c f t w).mpr hit⟩
  let u := fun j => (z j).toNat
  have zu (j) : (u j:ℤ)=z j := Int.toNat_of_nonneg (b j).1
  let y := param c.anchor c.rays u
  have val : evaluate f y≤t := by
    apply (cell_iff c f t u).mp
    have e (j) : (u j:ℝ)=(z j:ℝ) := by exact_mod_cast zu j
    simpa only [e] using ok
  have ub : ∀ i,(y i).natAbs < 2^width P f t := lifted c _ _ ab rb h u (fun j => (zu j).trans_le (b j).2)
  have big : inputBits P f t≤width P f t := by
    have base : inputBits P f t≤widthFor P f t := by unfold widthFor; omega
    exact base.trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have gates := CubicRawWitnessBudget.gates P f t y _ r big ub
  exact ⟨y,ub,gates.1.mpr ⟨CubicCellBitBounds.chart_feasible _ _ a dirs u,val⟩,encode_length y _ ub,gates.2⟩

/-- Exhaustive raw reduction. Only short cells with a copositive cubic
having an actual zero on the normalized cone can remain. -/
theorem raw_dichotomy (P : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank P≤4)
    (yes : ∃ x : Point n,inPoly P (rational x) ∧ evaluate f x≤t) :
    Accepted P f t ∨ ∃ (c : Cell n) (w : Fin c.rays.length → ℕ),
      ShortCell P f t c ∧ evaluate f (param c.anchor c.rays w)≤t ∧
      (∀ x∈box c.rays.length,0≤eval (high (chart c f t)) x) ∧
      ∃ x,Shell x ∧ eval (high (chart c f t)) x=0 := by
  classical
  obtain ⟨c,w,ha,d,count,ab,rb,val⟩ := (threshold_chart P f t).mp yes
  have hf : ShortCell P f t c := by
    refine ⟨ha,d,count,?_,?_⟩
    · intro i; rw [←Int.natCast_natAbs]; exact_mod_cast (value_fits P f t (ab i)).le
    · intro j i; apply (rb _ (List.get_mem _ _) i).trans (pow_le_pow_right₀ (by decide) _)
      unfold widthFor; omega
  rw [pullback_eval] at val
  by_cases neg : ∃ x∈box c.rays.length,eval (high (chart c f t)) x < 0
  · exact Or.inl (accepted_on_cell P f t r c hf w val (Or.inl neg))
  by_cases pos : ∀ x,Shell x → 0 < eval (high (chart c f t)) x
  · exact Or.inl (accepted_on_cell P f t r c hf w val (Or.inr pos))
  push_neg at neg pos
  obtain ⟨v,sh,nonpos⟩ := pos
  exact Or.inr ⟨c,w,hf,val,neg,v,sh,le_antisymm nonpos (neg v sh.1)⟩

end CubicRawRegularThreshold
