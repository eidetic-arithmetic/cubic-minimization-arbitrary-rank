import CubicRawQuadraticThreshold

namespace CubicIntegerDifference
open CubicPolyhedra CubicIntegerJets CubicIntegralChart CubicCompactInequality CubicShiftedJets CubicQuadraticLift CubicQuadraticThreshold
open CubicDifferences CubicOrthantReduction
variable {n : ℕ}

def terms (a : ℤ) (v : Point n) (m : Monomial n) : Input n :=
  (deltaTerm v m).map (fun t => (a*t.1.num,t.2))
def diff (f : Input n) (v : Point n) : Input n := f.flatMap (fun t => terms t.1 v t.2)

theorem eval_int (f : Input n) (x : Point n) : value f (real x)=(evalZ f x:ℝ) :=
  (CubicRawBoundedThreshold.parts f _).1.trans (split_eval f x)

private theorem terms_cast (a : ℤ) (v : Point n) (m : Monomial n) :
    objective (terms a v m)=scale (a:ℚ) (deltaTerm v m) := by
  have pair (i j : Fin n) : ((v i:ℚ)*v j).num=v i*v j := by rw [←Int.cast_mul,Rat.num_intCast]
  have tri (i j k : Fin n) : ((v i:ℚ)*v j*v k).num=v i*v j*v k := by rw [←Int.cast_mul,←Int.cast_mul,Rat.num_intCast]
  cases m <;> simp [objective,terms,scale,deltaTerm,pair,tri]

theorem represents (f : Input n) (v : Point n) : objective (diff f v)=delta (objective f) v := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    change objective (terms t.1 v t.2++diff f v)=scale (t.1:ℚ) (deltaTerm v t.2)++delta (objective f) v
    rw [show ∀ a b : Input n,objective (a++b)=objective a++objective b by intros; simp [objective],terms_cast,ih]

theorem quadratic (f : Input n) (v : Point n) : CubicQuadraticLift.IsQuadratic (diff f v) := by
  intro t ht; have h : ((t.1:ℚ),t.2)∈objective (diff f v) := List.mem_map.mpr ⟨t,ht,rfl⟩
  rw [represents] at h
  have low := delta_low (objective f) v _ h
  rcases t with ⟨a,m⟩; cases m <;> simp [deg,QuadraticPullback.Low] at low ⊢

theorem mass (f : Input n) (v : Point n) (R : ℕ) (height : ∀ i,|v i|≤(2:ℤ)^R) :
    CubicPolarChart.mass (diff f v)≤(2:ℤ)^(3*R+3)*CubicPolarChart.mass f := by
  let H : ℤ := 2^R
  have one : 1≤H := one_le_pow₀ (by decide)
  have sq : H≤H*H := by simpa using mul_le_mul_of_nonneg_left one (by omega : 0≤H)
  have cube : H*H≤H*H*H := by simpa using mul_le_mul_of_nonneg_left one (by positivity : 0≤H*H)
  have two (i j) : |v i*v j|≤H*H := by rw [abs_mul]; exact mul_le_mul (height i) (height j) (abs_nonneg _) (by omega)
  have three (i j k) : |v i*v j*v k|≤H*H*H := by rw [abs_mul]; exact mul_le_mul (two i j) (height k) (abs_nonneg _) (by positivity)
  have cap : (2:ℤ)^(3*R+3)=8*(H*H*H) := by rw [pow_add,Nat.mul_comm 3 R,pow_mul]; dsimp only [H]; ring
  have bd (a : ℤ) (m : Monomial n) : CubicPolarChart.mass (terms a v m)≤(2:ℤ)^(3*R+3)*|a| := by
    have pair (i j : Fin n) : ((v i:ℚ)*v j).num=v i*v j := by rw [←Int.cast_mul,Rat.num_intCast]
    have tri (i j k : Fin n) : ((v i:ℚ)*v j*v k).num=v i*v j*v k := by rw [←Int.cast_mul,←Int.cast_mul,Rat.num_intCast]
    let B := H*H*H
    have lin (i) := mul_le_mul_of_nonneg_left ((height i).trans (sq.trans cube)) (abs_nonneg a)
    have quad (i j) := mul_le_mul_of_nonneg_left ((two i j).trans cube) (abs_nonneg a)
    have cub (i j k) := mul_le_mul_of_nonneg_left (three i j k) (abs_nonneg a)
    rw [cap]; cases m with
    | constant => simp [terms,deltaTerm,CubicPolarChart.mass]; positivity
    | linear i => simp [terms,deltaTerm,CubicPolarChart.mass,abs_mul]; nlinarith only [lin i,abs_nonneg (a*v i),show 0≤H*H*H*|a| by positivity]
    | quadratic i j =>
      simp only [terms,deltaTerm,CubicPolarChart.mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,pair,Rat.num_intCast]
      simp only [abs_mul a]; nlinarith only [lin i,lin j,quad i j,show 0≤H*H*H*|a| by positivity]
    | cubic i j k =>
      simp only [terms,deltaTerm,CubicPolarChart.mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,tri,pair,Rat.num_intCast]
      simp only [abs_mul a]; nlinarith only [lin i,lin j,lin k,quad i j,quad i k,quad j k,cub i j k,show 0≤H*H*H*|a| by positivity]
  induction f with
  | nil => simp [diff,CubicPolarChart.mass]
  | cons t f ih =>
    have ap (a b : Input n) : CubicPolarChart.mass (a++b)=CubicPolarChart.mass a+CubicPolarChart.mass b := by simp [CubicPolarChart.mass]
    change CubicPolarChart.mass (terms t.1 v t.2++diff f v)≤_*(|t.1|+CubicPolarChart.mass f)
    rw [ap,mul_add]; exact add_le_add (bd ..) ih

theorem difference (f : Input n) (v x : Point n) :
    evalZ (diff f v) x=evalZ f (x+v)-evalZ f x := by
  have h := delta_eval (objective f) v x
  rw [←represents,←correct_eval,←correct_eval,←correct_eval] at h; exact_mod_cast h

/-- A genuinely negative transverse slope has a short lattice origin. -/
theorem negative_origin (f : Input n) (r : n≤4) (S R : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (v : Point n) (vB : ∀ i,|v i|≤(2:ℤ)^R) (neg : ∃ x : Point n,TernarySlices.nonneg x ∧ evalZ (diff f v) x<0) :
    ∃ y : Point n,TernarySlices.nonneg y ∧ evalZ (diff f v) y<0 ∧ boundedPoint (witnessWidth n (3*R+S+4)) y := by
  let d := diff f v
  let g : Input n := (1,.constant)::d
  have quad : CubicQuadraticLift.IsQuadratic g := by intro t h; rcases List.mem_cons.mp h with rfl|hd; exact (by simp [deg]); exact quadratic f v t hd
  have M := (mass f v R vB).trans (mul_le_mul_of_nonneg_left m (by positivity))
  rw [←pow_add] at M
  have size : CubicPolarChart.mass g≤(2:ℤ)^(3*R+S+4) := by
    change |(1:ℤ)|+CubicPolarChart.mass d≤_; rw [show 3*R+S+4=(3*R+3+S)+1 by omega,pow_succ]; norm_num
    have one := one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=3*R+3+S)
    change CubicPolarChart.mass d≤_ at M; omega
  have atPoint (x : Point n) : value g (real x)≤0 ↔ evalZ d x<0 := by
    rw [eval_int]; change ((1*1+evalZ d x:ℤ):ℝ)≤0 ↔ _
    norm_cast; omega
  obtain ⟨x,hx,lo⟩ := neg
  obtain ⟨y,hy,b⟩ := small_point n r g quad _ size x ⟨hx,(atPoint x).mpr lo⟩
  exact ⟨y,hy.1,(atPoint y).mp hy.2,b⟩

end CubicIntegerDifference
