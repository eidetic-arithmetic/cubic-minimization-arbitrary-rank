import CubicQuadraticThreshold

namespace CubicRawQuadraticThreshold
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction RationalProjection OneRecessionDirection
open CubicSmallFeasibleCells CubicIntegerJets CubicIntegralChart CubicShiftedJets CubicQuadraticLift
open CubicRawWitnessBudget CubicRawRayWitness CubicRawRegularThreshold CubicQuadraticThreshold
open CubicBitThreshold CubicSignedGates CubicCompactInequality CubicRawBitInput
variable {n : ℕ}

def DegreeTwo (f : Objective n) := ∀ t∈f,deg t.2≤2

theorem chart_quadratic (f : Objective n) (t : ℚ) (c : Cell n) (deg2 : DegreeTwo f) : IsQuadratic (chart c f t) := by
  have shiftedQ : DegreeTwo (shifted f t) := by
    intro a h; rcases List.mem_cons.mp h with rfl|hm
    · simp [deg]
    · exact deg2 _ hm
  have clearQ (g : Objective n) (d : DegreeTwo g) : IsQuadratic (CubicClearInput.clear g) := by
    induction g with
    | nil => intro _ h; simp [CubicClearInput.clear] at h
    | cons b g ih =>
      intro a h; rcases List.mem_cons.mp h with rfl|hm
      · exact d b List.mem_cons_self
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
        exact ih (fun v hv => d v (List.mem_cons_of_mem _ hv)) u hu
  have bound (g : Input n) (q : IsQuadratic g) : IsQuadratic (input c g) := by
    intro a h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp hu
    obtain ⟨⟨a,m⟩,hm,rfl⟩ := List.mem_map.mp hv
    have d := q _ hm
    have triple {i k : List (Factor c.rays.length)} {a : ℚ} (h : u∈expand3 a i k (unitFactor _)) : deg u.2≤2 := by
      obtain ⟨u₁,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨u₂,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨u₃,one,rfl⟩ := List.mem_map.mp h
      obtain rfl := List.mem_singleton.mp one
      rcases u₁ with ⟨z,_|a⟩ <;> rcases u₂ with ⟨w,_|b⟩ <;> simp [term,deg]
    cases m with
    | constant => obtain rfl := List.mem_singleton.mp mem; simp [deg]
    | linear i => exact triple mem
    | quadratic i j => exact triple mem
    | cubic i j k => simp [deg] at d
  exact bound _ (clearQ _ shiftedQ)

def width (A : List (Inequality n)) (f : Objective n) (t : ℚ) :=
  let W := widthFor A f t
  W+witnessWidth 4 (sizeBound (inputBits A f t) W+1)+4

theorem polynomial_width (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4) :
    width A f t≤(20*multiplier^4+7)*(inputBits A f t+6)^2 := by
  let W := widthFor A f t
  let L := inputBits A f t
  let T := (L+6)^2
  let K := multiplier^4
  have w : W≤3*T := width_polynomial A f t r
  have one : 1≤T := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega : L+6≠0))
  have l : L≤T := by dsimp [T]; nlinarith
  have e := Nat.mul_le_mul_left K (by omega : 2*L+3*W+7+1+1≤20*T)
  change W+K*(2*L+3*W+7+1+1)+4≤(20*K+7)*T
  nlinarith only [e,w,one]

theorem on_cell (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4) (c : Cell n)
    (s : ShortCell A f t c) (q : IsQuadratic (chart c f t)) (w : Fin c.rays.length → ℕ)
    (hit : evaluate f (param c.anchor c.rays w)≤t) :
    ∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t ∧ ∀ i,(x i).natAbs<2^width A f t := by
  obtain ⟨a,d,ct,ab,rb⟩ := s
  have h := ct.trans r
  let g := chart c f t
  let S := sizeBound (inputBits A f t) (widthFor A f t)+1
  have parts := CubicRawBoundedThreshold.parts g (real (intPoint w))
  have m := mass_bits A f t c _ h ab rb
  have size : CubicPolarChart.mass g≤(2:ℤ)^S := by rw [parts.2,pow_succ]; linarith only [m.1,m.2]
  have spec (u : Fin c.rays.length → ℕ) : value g (real (intPoint u))≤0 ↔ evaluate f (param c.anchor c.rays u)≤t := by
    rw [(CubicRawBoundedThreshold.parts g _).1]
    simpa only [real,intPoint,Int.cast_natCast] using cell_iff c f t u
  obtain ⟨y,hy,small⟩ := small_point _ h g q S size (intPoint w) ⟨fun i => Int.natCast_nonneg _,(spec w).mpr hit⟩
  let u := fun i => (y i).toNat
  have eq : intPoint u=y := funext (fun i => Int.toNat_of_nonneg (hy.1 i))
  have le : witnessWidth c.rays.length S≤witnessWidth 4 S :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold multiplier; omega) h)
  refine ⟨_,CubicCellBitBounds.chart_feasible _ _ a d u,(spec u).mp (by rw [eq]; exact hy.2),?_⟩
  exact lifted c _ _ ab rb h u (fun i => (Int.toNat_of_nonneg (hy.1 i)).trans_le ((small i).trans (pow_le_pow_right₀ (by decide) le)))

theorem threshold (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank A≤4) (q : DegreeTwo f) :
    (∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t) ↔ ∃ x : Point n,let B := width A f t
      (∀ i,(x i).natAbs<2^B) ∧ (run f A x t B).1=true ∧ witnessBits (fun i => encode B (x i))=2*n*B ∧
        (run f A x t B).2≤(inputBits A f t+6)*localBudget (inputBits A f t+6) B := by
  have a : inputBits A f t≤widthFor A f t := by unfold widthFor; omega
  have big : inputBits A f t≤width A f t := a.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  constructor
  · intro yes
    obtain ⟨c,w,anc,d,ct,ab,rb,hit⟩ := (threshold_chart A f t).mp yes
    have s : ShortCell A f t c := by
      refine ⟨anc,d,ct,?_,?_⟩
      · intro i; rw [←Int.natCast_natAbs]; exact_mod_cast (value_fits A f t (ab i)).le
      · intro j i; apply (rb _ (List.get_mem _ _) i).trans (pow_le_pow_right₀ (by decide) _); unfold widthFor; omega
    rw [pullback_eval] at hit
    obtain ⟨x,px,val,fit⟩ := on_cell A f t r c s (chart_quadratic f t c q) w hit
    have g := gates A f t x _ r big fit
    exact ⟨x,fit,g.1.mpr ⟨px,val⟩,encode_length _ _ fit,g.2⟩
  · rintro ⟨x,h,accept,_⟩; exact ⟨x,(gates A f t x _ r big h).1.mp accept⟩

end CubicRawQuadraticThreshold
