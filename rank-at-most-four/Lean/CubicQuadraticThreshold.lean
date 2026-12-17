import CubicQuadraticSingular
import CubicFreezeCoordinate
import CubicRawSingularThreshold

namespace CubicQuadraticThreshold
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open CubicQuadraticLift CubicQuadraticPolar CubicQuadraticSingular CubicChartWitness CubicTranslatedSublevel
open CubicRawSingularThreshold CubicOrthantReduction TernarySlices TernaryLineDescent IntegerLineOptimizer
open scoped BigOperators
variable {n : ℕ}

def real (x : Point n) : V n := fun i => x i
def Hit (f : Input n) (x : Point n) := nonneg x ∧ value f (real x)≤0
def boundedPoint (b : ℕ) (x : Point n) := ∀ i,x i≤(2:ℤ)^b
def stepWidth (S : ℕ) := chartWidth (S+3)+pointBits (S+3)+20*(S+3)+(S+1)

private theorem height (n : ℕ) (r : n≤4) (S : ℕ) : n.size*n+(4*n+2)*(S+1)≤20*(S+3) := by
  have a : n.size≤3 := (Nat.size_le.mpr (by omega : n<2^3))
  nlinarith only [Nat.mul_le_mul a r,Nat.mul_le_mul_right (S+1) (by omega : 4*n+2≤18)]

theorem drift (f : Input n) (q : IsQuadratic f) (z : Point n) (ker : ∀ i,∑ k,row f i k*z k=0) (x : Point n) (m : ℕ) :
    value f (real (line x z m))=value f (real x)+(m:ℝ)*((∑ i,lin f i*z i:ℤ):ℝ) := by
  have rows (i) : CubicMinorVertices.value (row f i) (real z)=0 := by
    unfold CubicMinorVertices.value real; exact_mod_cast ker i
  have b (u : V n) : bil f u (real z)=0 := by simp [bil,rows]
  have E := euler f (real z)
  rw [b] at E
  have eq : value (part 2 f) (real z)=0 := by linarith
  have L : value (part 1 f) (real z)=((∑ i,lin f i*z i:ℤ):ℝ) := by simp [linear,CubicMinorVertices.value,real]
  have ex := expansion f q (real x) (real z) (m:ℝ)
  have arg : real (line x z m)=(fun i => real x i+(m:ℝ)*real z i) := by funext i; simp [real,line]
  rw [arg,ex,b,eq,L,mul_zero,add_zero,add_zero] 

private theorem zeroValue (f : Input n) : value f (real (0:Point n))≤CubicPolarChart.mass f := by
  exact (abs_le.mp (value_bound f _ (by constructor <;> intro i <;> simp [real]))).2

theorem along (f : Input n) (q : IsQuadratic f) (S R : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (z : Point n) (nz : z≠0) (nn : nonneg z) (zb : boundedPoint R z)
    (ker : ∀ i,∑ k,row f i k*z k=0) (dr : ∑ k,lin f k*z k≤0) (x : Point n) (hit : Hit f x) :
    (∃ y,Hit f y ∧ boundedPoint (R+(S+1)) y) ∨ (∃ y,Hit f y ∧ ∃ j,y j≤(2:ℤ)^R) := by
  by_cases zero : ∑ k,lin f k*z k=0
  · obtain ⟨y,covered,k,e⟩ := split nz nn hit.1
    obtain ⟨yn,j,small⟩ := (faces_spec ..).mp covered
    have d := drift f q z ker y k
    rw [e,zero] at d; simp only [Int.cast_zero,mul_zero,add_zero] at d
    have abs : ((z j).natAbs:ℤ)=z j := (Int.natCast_natAbs _).trans (abs_of_nonneg (nn j))
    exact Or.inr ⟨y,⟨yn,d ▸ hit.2⟩,j,small.le.trans (abs.trans_le (zb j))⟩
  · let k : ℕ := 2^S+1
    have score : (∑ i,lin f i*z i:ℤ)≤ -1 := by omega
    have small := zeroValue f
    have q0 : value f (real (0:Point n))≤(2:ℝ)^S := small.trans (by exact_mod_cast m)
    let y := line 0 z (k:ℤ)
    have bound : (k:ℤ)≤(2:ℤ)^(S+1) := by
      dsimp [k]; push_cast; rw [pow_succ]; have := one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=S); omega
    refine Or.inl ⟨y,⟨ray_nonneg (fun _ => le_rfl) nn k,?_⟩,?_⟩
    · rw [show y=line 0 z k from rfl,drift f q z ker]
      have K : (k:ℝ)=(2:ℝ)^S+1 := by simp [k]
      have p := mul_le_mul_of_nonneg_left (show (((∑ i,lin f i*z i):ℤ):ℝ)≤ -1 by exact_mod_cast score) (Nat.cast_nonneg k)
      linarith only [q0,K,p]
    · intro i; change 0+(k:ℤ)*z i≤_; rw [zero_add,pow_add,mul_comm ((2:ℤ)^R)]
      exact mul_le_mul bound (zb i) (nn i) (by positivity)

private theorem lift_hit (f : Input n) (q : IsQuadratic f) (x : Point n) (nn : nonneg x) :
    value (lift f) (real x)≤0 ↔ value f (real x)≤0 := by
  rw [(formulas f q _).1]; have p : 0<1+total (real x) := by
    apply add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _ => by dsimp [real]; exact_mod_cast nn i))
  exact ⟨fun h => nonpos_of_mul_nonpos_right h p,fun h => mul_nonpos_of_nonneg_of_nonpos p.le h⟩

theorem step (f : Input n) (q : IsQuadratic f) (r : n≤4) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (x : Point n) (hit : Hit f x) :
    ∃ y,Hit f y ∧ (boundedPoint (stepWidth S) y ∨ ∃ j,y j≤(2:ℤ)^stepWidth S) := by
  classical
  let g := lift f
  have z := (lift_hit f q x hit.1).mpr hit.2
  have sz : CubicPolarChart.mass g≤(2:ℤ)^(S+3) := by
    rw [show CubicPolarChart.mass g=_ from CubicQuadraticLift.mass f,pow_add]; norm_num
    have bound : (n:ℤ)+1≤8 := by exact_mod_cast (show n+1≤8 by omega)
    apply (mul_le_mul bound m (CubicPolarChart.mass_nonneg _) (by norm_num)).trans_eq; ring
  have weak (a : ℕ) (h : a≤stepWidth S) : (2:ℤ)^a≤2^stepWidth S := pow_le_pow_right₀ (by decide) h
  have rt : ∀ (a : ℤ) (B : ℕ), (a:ℝ)≤(2:ℝ)^B → a≤(2:ℤ)^B := by intro a B h; exact_mod_cast h
  have parts := CubicRawBoundedThreshold.parts g (real x)
  by_cases neg : ∃ u∈box n,eval (high g) u<0
  · have hs (a b : ℤ) (h : a+b≤(2:ℤ)^(S+3)) (ha : 0≤a) (hb : 0≤b) : a≤2^(S+3) ∧ b≤2^(S+3) := by omega
    obtain ⟨a,b⟩ := hs _ _ (parts.2 ▸ sz) (CubicMomentRows.weight_nonneg _) (CubicMomentRows.weight_nonneg _)
    obtain ⟨y,small,okay⟩ := regular_witness (high g) (low g) (degrees g).1 (degrees g).2 r (S+3) a b (Or.inl neg)
      ⟨x,hit.1,parts.1 ▸ z⟩
    have lo := (CubicRawBoundedThreshold.parts g (real y)).1.trans_le okay
    exact ⟨y,⟨fun i => (small i).1,(lift_hit f q y (fun i => (small i).1)).mp lo⟩,
      Or.inl (fun i => (small i).2.trans (weak _ (by unfold stepWidth; omega)))⟩
  push_neg at neg
  have cop := CubicRawSingularThreshold.copositive g neg
  by_cases reg : Regular g
  · rcases local_reduction g r _ sz cop reg (real x) (fun i => by dsimp [real]; exact_mod_cast hit.1 i) z with all|⟨j,one⟩
    · exact ⟨x,hit,Or.inl fun i => (rt _ _ (all i)).trans (weak _ (by unfold stepWidth; omega))⟩
    · exact ⟨x,hit,Or.inr ⟨j,(rt _ _ one).trans (weak _ (by unfold stepWidth pointBits; omega))⟩⟩
  unfold Regular at reg; push_neg at reg
  obtain ⟨v,sh,z,crit,le⟩ := reg
  have base (u : V n) (nn : ∀ i,0≤u i) : 0≤value (part 2 f) u := by
    by_cases p : 0<total u
    · have h := cop u nn; rw [(formulas f q u).2.1] at h
      exact nonneg_of_mul_nonneg_right h p
    · have zero : u=0 := funext (fun i => le_antisymm ((Finset.single_le_sum (fun k _ => nn k) (Finset.mem_univ i)).trans (le_of_not_gt p)) (nn i))
      have atZero (g : Input n) : value (part 2 g) 0=0 := by
        induction g with
        | nil => rfl
        | cons t g ih =>
          rcases t with ⟨a,m⟩; cases m <;> simp [part,deg,cons_value,CubicShiftedJets.mon] at ih ⊢ <;> exact ih
      rw [zero,atZero]
  obtain ⟨w,nz,b,ker,lin⟩ := direction f q S m base v sh z crit le
  rcases along f q S _ m w nz (fun i => (b i).1) (fun i => (b i).2) ker lin x hit with ⟨y,h,a⟩|⟨y,h,j,a⟩
  · exact ⟨y,h,Or.inl (fun i => (a i).trans (weak _ (by unfold stepWidth; have := height n r S; omega)))⟩
  · exact ⟨y,h,Or.inr ⟨j,a.trans (weak _ (by unfold stepWidth; have := height n r S; omega))⟩⟩


def multiplier := 4*stepWidth 1+4
def witnessWidth (n S : ℕ) := multiplier^n*(S+1)

theorem step_linear (S : ℕ) : stepWidth S≤stepWidth 1*(S+1) := by
  simp only [stepWidth,chartWidth,CubicBoxHeight.rankFourWidth,pointBits,interiorBits,sides,CubicZeroFaceGap.shiftBits,CubicRealSublevel.bitWidth,CubicRealSublevel.dimensionBound]
  ring_nf
  omega

private theorem cast_insert {n : ℕ} (j : Fin (n+1)) (s : ℤ) (u : Point n) :
    real (j.insertNth s u)=j.insertNth (s:ℝ) (real u) := by
  funext i; refine j.succAboveCases ?_ (fun k => ?_) i <;> simp [real]

/-- Every soluble integral quadratic threshold in at most four nonnegative
coordinates has a point of width linear in the coefficient-mass bits. -/
theorem small_point (n : ℕ) (r : n≤4) (f : Input n) (q : IsQuadratic f) (S : ℕ)
    (m : CubicPolarChart.mass f≤(2:ℤ)^S) (x : Point n) (hit : Hit f x) :
    ∃ y,Hit f y ∧ boundedPoint (witnessWidth n S) y := by
  induction n generalizing S with
  | zero => exact ⟨x,hit,fun i => i.elim0⟩
  | succ n ih =>
    let B := stepWidth S
    let T := 3*B+S
    let V := witnessWidth (n+1) S
    have b : B≤stepWidth 1*(S+1) := step_linear S
    have M1 : 1≤ multiplier := by unfold multiplier; omega
    have hpow : 1≤ multiplier^n := one_le_pow₀ M1
    have TL : T+1≤ multiplier*(S+1) := by dsimp [T,multiplier]; nlinarith only [b,Nat.zero_le S,Nat.zero_le (stepWidth 1*(S+1))]
    have bT : B≤T+1 := by dsimp [T]; omega
    have grow : witnessWidth n T≤V := by
      change multiplier^n*(T+1)≤ multiplier^(n+1)*(S+1)
      rw [pow_succ,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ TL
    have side : B≤V := bT.trans ((Nat.le_mul_of_pos_left (T+1) (by omega : 0< multiplier^n)).trans grow)
    obtain ⟨y,hy,all|⟨j,small⟩⟩ := step f q r S m x hit
    · exact ⟨y,hy,fun i => (all i).trans (pow_le_pow_right₀ (by decide) side)⟩
    let s := y j
    let g := CubicFreezeCoordinate.freeze j s f
    let w : Point n := j.removeNth y
    have cast : j.insertNth s w=y := Fin.insertNth_self_removeNth j y
    have ev (u : Point n) : value g (real u)=value f (real (j.insertNth s u)) := by
      rw [cast_insert]; exact CubicFreezeCoordinate.correct j s f _
    have hw : Hit g w := ⟨fun i => hy.1 (j.succAbove i),by rw [ev,cast]; exact hy.2⟩
    have qg := CubicFreezeCoordinate.degree j s f q
    have mg := CubicFreezeCoordinate.mass j s f B (by rw [abs_of_nonneg (hy.1 j)]; exact small)
    have sz : CubicPolarChart.mass g≤(2:ℤ)^T := by
      apply mg.trans; rw [show T=3*B+S from rfl,pow_add]; exact mul_le_mul_of_nonneg_left m (pow_nonneg (by decide) _)
    obtain ⟨u,hu,ub⟩ := ih (by omega) g qg T sz w hw
    let v : Point (n+1) := j.insertNth s u
    have h (i : Fin (n+1)) : 0≤v i ∧ v i≤(2:ℤ)^V := by
      refine j.succAboveCases ?_ (fun k => ?_) i
      · simp only [v,Fin.insertNth_apply_same]; exact ⟨hy.1 j,small.trans (pow_le_pow_right₀ (by decide) side)⟩
      · simp only [v,Fin.insertNth_apply_succAbove]; exact ⟨hu.1 k,(ub k).trans (pow_le_pow_right₀ (by decide) grow)⟩
    exact ⟨v,⟨fun i => (h i).1,(ev u) ▸ hu.2⟩,fun i => (h i).2⟩

end CubicQuadraticThreshold
