import CubicRawWitnessBudget
import CubicClearInput

namespace CubicRawRayWitness
open CubicPolyhedra CubicIntegerJets CubicRawWitnessBudget IntegerLineOptimizer
open CubicSmallFeasibleCells CubicMinorVertices OneRecessionDirection IntegerMonoidCover RationalProjection
variable {n : ℕ}

theorem eval_height (f : Input n) (H D : ℤ) (hh : 0≤H) (hd : 1≤D) (hf : ∀ a∈f,|a.1|≤H)
    (x : Point n) (hx : ∀ i,|x i|≤D) : |evalZ f x|≤f.length*(H*D^3) := by
  have m (q : Monomial n) : |mon x q|≤D^3 := by
    have d := le_trans (by decide : (0:ℤ)≤1) hd
    have two (i j) : |x i*x j|≤D*D := by rw [abs_mul]; exact mul_le_mul (hx i) (hx j) (abs_nonneg _) d
    have dd : D≤D*D := by simpa using mul_le_mul_of_nonneg_left hd d
    have three : D*D≤D^3 := by rw [pow_succ,pow_two]; simpa using mul_le_mul_of_nonneg_left hd (mul_nonneg d d)
    cases q with
    | constant => simpa [mon] using hd.trans (dd.trans three)
    | linear i => exact (hx i).trans (dd.trans three)
    | quadratic i j => exact (two i j).trans three
    | cubic i j k =>
      change |x i*x j*x k|≤_; rw [abs_mul,pow_succ,pow_two]
      exact mul_le_mul (two i j) (hx k) (abs_nonneg _) (mul_nonneg d d)
  induction f with
  | nil => simp [evalZ]
  | cons t ts ih =>
    have b := mul_le_mul (hf t List.mem_cons_self) (m t.2) (abs_nonneg _) hh
    have rest := ih (fun u hu => hf u (List.mem_cons_of_mem _ hu))
    change |t.1*mon x t.2+evalZ ts x|≤_
    apply (abs_add_le ..).trans
    rw [←abs_mul] at b
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [b,rest]

def interpolate (z : ℤ → ℤ) : Cubic :=
  ⟨-z 0+3*z 1-3*z 2+z 3,6*z 0-15*z 1+12*z 2-3*z 3,
    -11*z 0+18*z 1-9*z 2+2*z 3,6*z 0⟩

theorem interpolation (g : RatCubic) (z : ℤ → ℤ) (hz : ∀ i,(z i:ℚ)=g.eval i) (k : ℤ) :
    (interpolate z).eval k=6*z k := by
  apply (Int.cast_injective (α:=ℚ))
  simp only [interpolate,Cubic.eval,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_ofNat,hz,RatCubic.eval]
  push_cast; ring

def stop (p : Cubic) := p.b.natAbs+p.c.natAbs+p.d.natAbs+2

theorem hit_early (p : Cubic) (k : ℕ) (ok : p.eval k≤0) :
    ∃ j : ℕ,j≤stop p ∧ p.eval j≤0 := by
  by_cases early : k≤stop p
  · exact ⟨k,early,ok⟩
  by_cases down : p.neg.Positive
  · refine ⟨stop p,le_rfl,?_⟩
    have bound := Cubic.tail p.neg down (stop p) (by simp [Cubic.cutoff,Cubic.neg,stop]; omega)
    rw [Cubic.eval_neg] at bound; change -p.d+(stop p:ℤ)≤ -p.eval (stop p) at bound
    have mag : p.d < (stop p:ℤ) := by unfold stop; omega
    omega
  by_cases up : p.Positive
  · have tail := Cubic.tail p up k (by unfold Cubic.cutoff; unfold stop at early; omega)
    dsimp [stop] at early; omega
  · have eq : p.a=0 ∧ p.b=0 ∧ p.c=0 := by
      simp only [Cubic.Positive,Cubic.neg] at up down; omega
    exact ⟨0,Nat.zero_le _,by simpa [Cubic.eval,eq.1,eq.2.1,eq.2.2] using ok⟩

theorem cut_height (z : ℤ → ℤ) (H : ℤ) (h : ∀ i : Fin 4,|z i.val|≤H) :
    (stop (interpolate z):ℤ)≤82*H+2 := by
  have m0 := abs_le.mp (h 0); have m1 := abs_le.mp (h 1)
  have m2 := abs_le.mp (h 2); have m3 := abs_le.mp (h 3)
  change -H≤z 0 ∧ z 0≤H at m0; change -H≤z 1 ∧ z 1≤H at m1
  change -H≤z 2 ∧ z 2≤H at m2; change -H≤z 3 ∧ z 3≤H at m3
  have b : |(interpolate z).b|≤36*H := abs_le.mpr (by dsimp [interpolate]; constructor <;> linarith only [m0.1,m0.2,m1.1,m1.2,m2.1,m2.2,m3.1,m3.2])
  have c : |(interpolate z).c|≤40*H := abs_le.mpr (by dsimp [interpolate]; constructor <;> linarith only [m0.1,m0.2,m1.1,m1.2,m2.1,m2.2,m3.1,m3.2])
  have d : |(interpolate z).d|≤6*H := abs_le.mpr (by dsimp [interpolate]; constructor <;> linarith only [m0.1,m0.2])
  simp only [stop,Nat.cast_add,Nat.cast_ofNat,Int.natCast_natAbs]; linarith only [b,c,d]

def shifted (f : Objective n) (t : ℚ) : Objective n := (-t,.constant)::f
theorem shifted_iff (f : Objective n) (t : ℚ) (x : Point n) :
    evalZ (CubicClearInput.clear (shifted f t)) x≤0 ↔ evaluate f x≤t := by
  have h := (correct_eval (CubicClearInput.clear (shifted f t)) x).trans (CubicClearInput.evaluate_clear _ _)
  have pos : (0:ℚ)<CubicClearInput.denom (shifted f t) := by exact_mod_cast CubicClearInput.denominator_pos _
  have val : evaluate (shifted f t) x= -t+evaluate f x := by change -t*1+_= _; rw [mul_one]; rfl
  rw [val] at h
  calc
    _ ↔ ((evalZ (CubicClearInput.clear (shifted f t)) x):ℚ)≤0 := by exact_mod_cast Iff.rfl
    _ ↔ _ := by rw [h]; constructor
                · intro q; have := nonpos_of_mul_nonpos_right q pos; linarith
                · intro q; exact mul_nonpos_of_nonneg_of_nonpos pos.le (by linarith)

theorem shifted_size (P : List (Inequality n)) (f : Objective n) (t : ℚ) :
    CubicClearInput.fields (shifted f t)≤ inputBits P f t ∧ (shifted f t).length≤ inputBits P f t := by
  have eq (a : Objective n) : CubicClearInput.fields a=(a.map fun j => ratBits j.1).sum := by
    induction a with | nil => rfl | cons a l ih => simp [CubicClearInput.fields,ratBits,ih]
  simp only [shifted,CubicClearInput.fields,Rat.neg_num,Int.natAbs_neg,Rat.neg_den,eq,List.length_cons]
  unfold inputBits ratBits
  simp only [List.map_cons,List.sum_cons,Rat.neg_num,Int.natAbs_neg,Rat.neg_den]; omega

/-- The first threshold hit on any integral ray with short origin and direction
has a short parameter, including rays whose cubic or quadratic part vanishes. -/
theorem ray (P : List (Inequality n)) (f : Objective n) (t : ℚ) (a v : Point n) (W : ℕ)
    (ha : ∀ i,|a i|≤(2:ℤ)^W) (hv : ∀ i,|v i|≤(2:ℤ)^W) (k : ℕ) (ok : evaluate f (line a v k)≤t) :
    let L := inputBits P f t
    ∃ j : ℕ,j≤2^(2*L+3*W+13) ∧ evaluate f (line a v j)≤t := by
  let L := inputBits P f t; let F := shifted f t; let z := fun k => evalZ (CubicClearInput.clear F) (line a v k)
  have sz := shifted_size P f t
  let m := onLine (objective (CubicClearInput.clear F)) a v
  have repr (u) : (z u:ℚ)=m.eval u := (correct_eval _ _).trans (restrict_eval _ _ _ _).symm
  have ip := interpolation m z repr
  have hz : (interpolate z).eval k≤0 := by rw [ip]; have h := (shifted_iff f t _).mpr ok; change z k≤0 at h; omega
  obtain ⟨j,hs,jh⟩ := hit_early _ _ hz
  refine ⟨j,?_,(shifted_iff f t _).mp ?_⟩
  · let D : ℤ := 2^(W+2)
    have dd : 1≤D := one_le_pow₀ (by decide)
    have sField : CubicClearInput.fields F≤L := sz.1
    have big (i : Fin 4) (b) : |line a v i.val b|≤D := by
      change |a b+(i.val:ℤ)*v b|≤_
      have h := (abs_add_le ..).trans (add_le_add (ha b) (show |(i.val:ℤ)*v b|≤3*2^W by
        rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]; exact mul_le_mul (by exact_mod_cast (show i.val≤3 by omega) : (i.val:ℤ)≤3) (hv b) (abs_nonneg _) (by decide)))
      dsimp [D]; rw [pow_add]; norm_num; linarith
    have score (i : Fin 4) : |z i.val|≤(2:ℤ)^(2*L+3*W+6) := by
      have cap := eval_height (CubicClearInput.clear F) ((2:ℤ)^L) D (by positivity) dd
        (fun a ha => (CubicClearInput.coefficient_bound F a ha).trans (pow_le_pow_right₀ (by decide) sField))
        _ (big i)
      rw [CubicClearInput.cleared_length] at cap
      have len : (F.length:ℤ)≤(2:ℤ)^L := by exact_mod_cast (sz.2.trans (Nat.lt_two_pow_self.le))
      apply cap.trans
      apply (mul_le_mul_of_nonneg_right len (by dsimp [D]; positivity)).trans_eq
      dsimp [D]; rw [←pow_mul,←pow_add,←pow_add]; congr 1; ring
    have b := cut_height z _ score
    have p : 1≤(2:ℤ)^(2*L+3*W+6) := one_le_pow₀ (by decide)
    have cut : (j:ℤ)≤(2:ℤ)^(2*L+3*W+13) := by
      rw [show 2*L+3*W+13=(2*L+3*W+6)+7 by omega,pow_add]; norm_num
      have a : (j:ℤ)≤stop (interpolate z) := by exact_mod_cast hs
      linarith only [a,b,p]
    exact_mod_cast cut
  · rw [ip] at jh; change z j≤0; omega

def pointWidth (P : List (Inequality n)) (f : Objective n) (t : ℚ) := 2*inputBits P f t+4*widthFor P f t+15

theorem width_bound (P : List (Inequality n)) (f : Objective n) (t : ℚ) (hr : rank P≤4) :
    pointWidth P f t≤16*(inputBits P f t+6)^2 := by
  have cap := width_polynomial P f t hr
  unfold pointWidth; nlinarith only [cap,Nat.zero_le ((inputBits P f t)^2)]

theorem lift_ray {L W : ℕ} (a v : Point n) (ha : ∀ i,|a i|≤(2:ℤ)^W) (hv : ∀ i,|v i|≤(2:ℤ)^W)
    (j : ℕ) (bound : j≤2^(2*L+3*W+13)) : ∀ i,(line a v j i).natAbs<2^(2*L+4*W+15) := by
  let k := 2*L+3*W+13
  have h : (j:ℤ)≤(2:ℤ)^k := by exact_mod_cast bound
  intro i
  have b : |line a v j i|≤(2:ℤ)^W+(2:ℤ)^k*2^W := by
    apply (abs_add_le ..).trans; apply add_le_add (ha i)
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul h (hv i) (abs_nonneg _) (by positivity)
  have low : (2:ℤ)^W≤(2:ℤ)^k*2^W := by
    simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=k)) (by positivity : (0:ℤ)≤2^W)
  have wid : 2*L+4*W+15=(k+W)+2 := by dsimp [k]; omega
  have g : |line a v j i|<(2:ℤ)^(2*L+4*W+15) := by
    rw [wid,pow_add,pow_add]; norm_num
    linarith only [b,low,show (0:ℤ)<2^k*2^W by positivity]
  exact_mod_cast (show ((line a v j i).natAbs:ℤ)<(2:ℤ)^(2*L+4*W+15) by simpa using g)

theorem rank_one_point (P : List (Inequality n)) (f : Objective n) (t : ℚ) (rank1 : rank P≤1)
    (yes : ∃ x : Point n,inPoly P (rational x) ∧ evaluate f x≤t) :
    ∃ x : Point n,inPoly P (rational x) ∧ evaluate f x≤t ∧ ∀ i,(x i).natAbs<2^pointWidth P f t := by
  obtain ⟨x,px,fx⟩ := yes
  obtain ⟨⟨a,vs⟩,⟨z,ze⟩,aok,dirs,count,asmall,vsmall⟩ := small_cell P x px
  let W := widthFor P f t
  have ab (i) : |a i|≤(2:ℤ)^W := by
    rw [←Int.natCast_natAbs]; exact_mod_cast (value_fits P f t (asmall i)).le
  have ub : height (n+1) (rowBudget P)≤W := by dsimp [W,widthFor]; omega
  cases vs with
  | nil =>
    change a=x at ze; subst x
    refine ⟨a,aok,fx,fun i => (value_fits P f t (asmall i)).trans_le ?_⟩
    apply Nat.pow_le_pow_right (by decide); unfold pointWidth; omega
  | cons v tail =>
    have sz : (v::tail).length≤1 := count.trans rank1
    have nil := List.length_eq_zero_iff.mp (show tail.length=0 by simp only [List.length_cons] at sz; omega)
    subst tail
    have vb (i) : |v i|≤(2:ℤ)^W := (vsmall v List.mem_cons_self i).trans (pow_le_pow_right₀ (by decide) ub)
    let i0 : Fin ([v] : List (Point n)).length := ⟨0,by simp⟩
    change line a v (z i0)=x at ze
    rw [←ze] at fx
    obtain ⟨j,limit,hit⟩ := ray P f t a v W ab vb (z i0) fx
    refine ⟨line a v j,?_,hit,lift_ray a v ab vb j limit⟩
    exact CubicCellBitBounds.chart_feasible P ⟨a,[v]⟩ aok dirs (fun _ => j)

theorem rank_one (P : List (Inequality n)) (f : Objective n) (t : ℚ) (hr : rank P≤1) :
    (∃ x : Point n,inPoly P (rational x) ∧ evaluate f x≤t) ↔
    ∃ x : Point n,let w := pointWidth P f t
      (∀ i,(x i).natAbs<2^w) ∧ (CubicRawBitInput.run f P x t w).1=true ∧
      witnessBits (fun i => CubicSignedGates.encode w (x i))=2*n*w ∧ w≤16*(inputBits P f t+6)^2 ∧
      (CubicRawBitInput.run f P x t w).2≤(inputBits P f t+6)*CubicBitThreshold.localBudget (inputBits P f t+6) w := by
  let W := pointWidth P f t
  have big : inputBits P f t≤W := by dsimp [W,pointWidth]; omega
  have rank4 : rank P≤4 := by omega
  constructor
  · intro yes
    obtain ⟨x,px,fx,sz⟩ := rank_one_point P f t hr yes
    obtain ⟨pass,cost⟩ := gates P f t x W rank4 big sz
    exact ⟨x,sz,pass.mpr ⟨px,fx⟩,encode_length x W sz,width_bound P f t rank4,cost⟩
  · rintro ⟨x,sz,pass,_⟩; exact ⟨x,(gates P f t x W rank4 big sz).1.mp pass⟩

end CubicRawRayWitness
