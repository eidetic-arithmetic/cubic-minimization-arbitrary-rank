import CubicIntegerDifference

namespace CubicConcaveDirection
open CubicPolyhedra CubicIntegerJets CubicIntegerDifference CubicQuadraticThreshold CubicCompactInequality
open CubicOrthantReduction IntegerLineOptimizer TernarySlices TernaryLineDescent
variable {n : ℕ}

def Concave (f : Input n) (v : Point n) : Prop :=
  ∀ x,nonneg x → evalZ (diff f v) (x+v)≤evalZ (diff f v) x

def originBits (n S R : ℕ) := witnessWidth n (3*R+S+4)
def pointWidth (n S R : ℕ) := 4*originBits n S R+S+R+3

theorem eval_bound (f : Input n) (y : Point n) (U : ℕ) (height : ∀ i,|y i|≤(2:ℤ)^U) :
    |evalZ f y|≤(2:ℤ)^(3*U)*CubicPolarChart.mass f := by
  let H : ℤ := 2^U
  have h1 : 1≤H := one_le_pow₀ (by decide)
  have h0 : 0≤H := by omega
  have p2 : H≤H*H := by simpa using mul_le_mul_of_nonneg_left h1 h0
  have p3 : H*H≤H*H*H := by simpa using mul_le_mul_of_nonneg_left h1 (mul_nonneg h0 h0)
  have two (i j) := mul_le_mul (height i) (height j) (abs_nonneg _) h0
  have three (i j k) := mul_le_mul (two i j) (height k) (abs_nonneg _) (mul_nonneg h0 h0)
  have monB (m : Monomial n) : |CubicIntegerJets.mon y m|≤H*H*H := by
    cases m with
    | constant => simpa [CubicIntegerJets.mon] using h1.trans (p2.trans p3)
    | linear i => exact (height i).trans (p2.trans p3)
    | quadratic i j => simpa [CubicIntegerJets.mon,abs_mul] using (two i j).trans p3
    | cubic i j k => simpa [CubicIntegerJets.mon,abs_mul] using three i j k
  have eq : (2:ℤ)^(3*U)=H*H*H := by rw [Nat.mul_comm 3 U,pow_mul]; ring
  induction f with
  | nil => simp [evalZ,CubicPolarChart.mass]
  | cons t f ih =>
    change |t.1*CubicIntegerJets.mon y t.2+evalZ f y|≤_*(|t.1|+CubicPolarChart.mass f)
    apply (abs_add_le ..).trans
    rw [abs_mul,mul_add]; apply add_le_add _ ih
    rw [eq,mul_comm]; exact mul_le_mul_of_nonneg_right (monB _) (abs_nonneg _)

private theorem hit_iff (f : Input n) (x : Point n) : Hit f x ↔ nonneg x ∧ evalZ f x≤0 := by
  unfold Hit; rw [eval_int]; norm_cast

theorem representative (f : Input n) (r : n≤4) (S R : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (v : Point n) (nz : v≠0) (nn : nonneg v) (size : ∀ i,|v i|≤(2:ℤ)^R) (concave : Concave f v)
    (x : Point n) (hx : Hit f x) :
    ∃ z,Hit f z ∧ (boundedPoint (pointWidth n S R) z ∨ ∃ j,z j≤(2:ℤ)^R) := by
  classical
  by_cases lower : ∃ y : Point n,nonneg y ∧ evalZ (diff f v) y<0
  · obtain ⟨y,yn,sy,yB⟩ := negative_origin f r S R m v size lower
    let U := originBits n S R
    have mono (t : ℕ) : evalZ (diff f v) (line y v t)≤evalZ (diff f v) y := by
      induction t with
      | zero => simp
      | succ t ih => rw [ray_succ]; exact (concave _ (ray_nonneg yn nn t)).trans ih
    have hits (t : ℕ) : evalZ f (line y v t)≤evalZ f y-(t:ℤ) := by
      induction t with
      | zero => simp
      | succ t ih =>
        have h := difference f v (line y v t)
        have s := mono t
        rw [←ray_succ] at h; simp only [Nat.cast_succ] at h ⊢; omega
    let t := (evalZ f y).natAbs+1
    let z := line y v (t:ℤ)
    have ok : evalZ f z≤0 := by
      have h := hits t; change evalZ f z≤_ at h
      have le : evalZ f y≤((evalZ f y).natAbs:ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self _
      dsimp only [t] at h; simp only [Nat.cast_add,Nat.cast_one] at h; linarith only [h,le]
    have yh (i) : |y i|≤(2:ℤ)^U := by rw [abs_of_nonneg (yn i)]; exact yB i
    have ub := (eval_bound f y U yh).trans (mul_le_mul_of_nonneg_left m (pow_nonneg (by decide) _))
    rw [←pow_add] at ub
    have tb : (t:ℤ)≤(2:ℤ)^(3*U+S+1) := by
      dsimp [t]; push_cast; rw [pow_succ]
      have := one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=3*U+S); omega
    refine ⟨z,(hit_iff ..).mpr ⟨ray_nonneg yn nn t,ok⟩,Or.inl ?_⟩
    intro i
    have prod := mul_le_mul tb ((le_abs_self _).trans (size i)) (nn i) (pow_nonneg (by decide) _)
    rw [←pow_add] at prod
    let E := 3*U+S+1+R
    have eq : pointWidth n S R=(U+E)+2 := by dsimp [pointWidth,U,E]; omega
    have one (a b : ℕ) (le : a≤b) : (2:ℤ)^a≤2^b := pow_le_pow_right₀ (by decide) le
    change y i+(t:ℤ)*v i≤_; rw [eq,pow_add (2:ℤ) (U+E) 2]; norm_num
    have a := (yB i).trans (one U (U+E) (by omega))
    have b := prod.trans (one E (U+E) (by omega)); linarith only [a,b,show (0:ℤ)≤2^(U+E) by positivity]
  · push_neg at lower
    obtain ⟨y,covered,t,eq⟩ := split nz nn hx.1
    obtain ⟨yn,j,small⟩ := (faces_spec ..).mp covered
    have lower' (k : ℕ) : evalZ f y≤evalZ f (line y v k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h := lower _ (ray_nonneg yn nn k)
        rw [difference,←ray_succ] at h; omega
    have le := lower' t; rw [eq] at le
    exact ⟨y,(hit_iff ..).mpr ⟨yn,le.trans ((hit_iff ..).mp hx).2⟩,Or.inr ⟨j,small.le.trans ((Int.natCast_natAbs _).trans_le (size j))⟩⟩

open CubicCriticalTail CubicSecondOrder TernaryLeading CubicDifferences in
theorem critical_concave (f : Input (n+1)) (cop : CubicSecondOrder.copositive (objective f)) (v : Point (n+1)) (c : critical (objective f) v) :
    Concave f v := by
  obtain ⟨_,nn,zero,grad,Q⟩ := c
  have hz : form (objective f) (castPoint v)=0 := by unfold castPoint; rw [←lead_eq]; exact_mod_cast zero
  have h1 : derivH (objective f) (castPoint v) 1=0 := by rw [←delta_quad]; exact_mod_cast grad
  have h2 := inward_zero (objective f) cop (x:=castPoint v) (fun i => by change (0:ℝ)≤v i; exact_mod_cast nn i) hz h1
  intro x _
  have e := second_identity (objective f) v x
  have ee : quad (objective f) (castPoint v)=(lowQ (objective f) v:ℝ) := (lowQ_eq ..).symm
  rw [delta_eval,←represents,←correct_eval,←correct_eval,hz,h2,ee] at e
  have s : (0:ℝ)≥lowQ (objective f) v := by exact_mod_cast Q
  push_cast at e
  have real : (evalZ (diff f v) (x+v):ℝ)≤(evalZ (diff f v) x:ℝ) := by linarith only [s,e]
  exact_mod_cast real

end CubicConcaveDirection
