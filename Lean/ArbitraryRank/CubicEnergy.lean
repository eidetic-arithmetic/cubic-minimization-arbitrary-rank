import CubicSeparation

/-! Weighted Cauchy inequalities at a single scale. In particular a
lower level times one top transverse displacement gives a small term.
No chosen square roots or logarithms are needed. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι κ : Type} {T t x y a b c : ℝ*}

theorem Small.abs (hx : Small T x) : Small T |x| := by
  rcases le_total 0 x with h|h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h];exact hx.neg

theorem Small.of_abs_le (hy : Small T y) (he : |x| ≤ |y|) : Small T x := by
  intro s hs
  apply Near.of_abs_le (hy.abs hs.abs)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

theorem Small.of_le (hy : Small T y) (hx : 0 ≤ x) (he : x ≤ y) : Small T x :=
  hy.of_abs_le (by rw [abs_of_nonneg hx];exact he.trans (le_abs_self _))

def SlowV (T : ℝ*) (x : Space ι) : Prop := ∀ i, Slow T (x i)
def SmallV (T : ℝ*) (x : Space ι) : Prop := ∀ i, Small T (x i)
/-- Squared scale in each of the transverse coordinates. -/
def Narrow (T : ℝ*) (x : Space ι) : Prop := ∀ i, Slow T (T * (x i)^2)

variable {u v w : Space ι}

theorem SlowV.of_lim (hT : Huge T) (hu : LimV u) : SlowV T u := fun i => hT.slow (hu i)
theorem SlowV.add (hT : Huge T) (hu : SlowV T u) (hv : SlowV T v) : SlowV T (u+v) :=
  fun i => (hu i).add hT (hv i)
theorem SlowV.sub (hT : Huge T) (hu : SlowV T u) (hv : SlowV T v) : SlowV T (u-v) :=
  fun i => (hu i).sub hT (hv i)
theorem SlowV.smul (hu : SlowV T u) (hx : Slow T x) : SlowV T (x • u) := fun i => hx.mul (hu i)

theorem Narrow.small (hT : Huge T) (hu : Narrow T u) : SmallV T u := by
  intro i
  apply Small.of_sq _ hT
  simpa only [inv_mul_cancel_left₀ hT.pos.ne'] using hT.small_inv.mul (hu i)
theorem SmallV.slow (hT : Huge T) (hu : SmallV T u) : SlowV T u := fun i => (hu i).slow hT
theorem Narrow.slow (hT : Huge T) (hu : Narrow T u) : SlowV T u := (hu.small hT).slow hT

theorem narrow_mul (hT : Huge T) (hx : Slow T (T*x^2)) (hy : Slow T (T*y^2)) :
    Slow T (T*(x*y)) := by
  apply Slow.of_sq hT
  convert hx.mul hy using 1;ring

theorem weighted_slow (hT : Huge T) (hc : c^2 ≤ a*b)
    (ha : Slow T (t*a)) (hb : Slow T (t*b)) : Slow T (t*c) := by
  apply Slow.of_sq hT
  apply (ha.mul hb).of_le (sq_nonneg _)
  rw [mul_pow,show t*a*(t*b) = t^2 * (a*b) by ring]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

theorem weighted_small (hT : Huge T) (ht : 0 < t) (hl : Small T (t/T))
    (hc : c^2 ≤ a*b) (ha : Slow T (T*a)) (hb : Slow T (t*b)) : Small T (t*c) := by
  apply Small.of_sq _ hT
  apply (hl.mul (ha.mul hb)).of_le (sq_nonneg _)
  have hn := hT.pos.ne'
  rw [mul_pow,show t/T*(T*a*(t*b)) = t^2 * (a*b) by field_simp]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

theorem slow_sq_add (hT : Huge T) (ht : 0 ≤ t)
    (hx : Slow T (t*x^2)) (hy : Slow T (t*y^2)) : Slow T (t*(x+y)^2) := by
  apply ((hT.slow (Std.ofNat 2).lim).mul (hx.add hT hy)).of_le (mul_nonneg ht (sq_nonneg _))
  rw [← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (x-y)]) ht

theorem slow_sq_sum (hT : Huge T) (ht : 0 ≤ t) {σ : Type*} {s : Finset σ} {f : σ → ℝ*}
    (hf : ∀ i ∈ s, Slow T (t * (f i)^2)) : Slow T (t * (∑ i ∈ s, f i)^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hT.slow Lim.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact slow_sq_add hT ht (hf _ (Finset.mem_insert_self ..))
      (ih fun j h => hf j (Finset.mem_insert_of_mem h))

theorem slow_sq_mul (hx : Slow T (t*x^2)) (hy : Slow T y) :
    Slow T (t*(x*y)^2) := by rw [mul_pow,← mul_assoc];exact hx.mul hy.sq

variable [Fintype ι]

theorem StdL.slow {l : Form ι} (hl : StdL l) (hT : Huge T) (hu : SlowV T u) :
    Slow T (l u) := by
  rw [Form.expand]
  exact Slow.sum hT fun i _ => (hu i).mul (hT.slow (hl (unitV_std i)).lim)

theorem StdL.narrow {l : Form ι} (hl : StdL l) (hT : Huge T) (hu : Narrow T u) :
    Slow T (T*(l u)^2) := by
  rw [Form.expand]
  exact slow_sq_sum hT hT.pos.le fun i _ =>
    slow_sq_mul (hu i) (hT.slow (hl (unitV_std i)).lim)

theorem StdT.slow {B : Trilin ι} (hB : StdT B) (hT : Huge T)
    (hu : SlowV T u) (hv : SlowV T v) (hw : SlowV T w) : Slow T (B u v w) := by
  rw [Trilin.expand]
  exact Slow.sum hT fun k _ => Slow.sum hT fun j _ => Slow.sum hT fun i _ =>
    (hw k).mul ((hv j).mul ((hu i).mul (hT.slow
      (hB (unitV_std i) (unitV_std j) (unitV_std k)).lim)))

theorem StdT.small {B : Trilin ι} (hB : StdT B) (hT : Huge T)
    (hu : SmallV T u) (hv : SlowV T v) (hw : SlowV T w) : Small T (B u v w) := by
  rw [Trilin.expand]
  exact Small.sum fun k _ => Small.sum fun j _ => Small.sum fun i _ =>
    (hw k).mul_small ((hv j).mul_small ((hu i).mul (hT.slow
      (hB (unitV_std i) (unitV_std j) (unitV_std k)).lim)))

theorem StdT.energy {B : Trilin ι} (hB : StdT B) (hT : Huge T)
    (hu : SlowV T u) (hv : Narrow T v) (hw : Narrow T w) :
    Slow T (T * B u v w) := by
  rw [Trilin.expand]
  simp only [Finset.mul_sum]
  refine Slow.sum hT fun k _ => Slow.sum hT fun j _ => Slow.sum hT fun i _ => ?_
  rw [← mul_assoc (w k),← mul_assoc T]
  exact (narrow_mul hT (hw k) (hv j)).mul ((hu i).mul (hT.slow
    (hB (unitV_std i) (unitV_std j) (unitV_std k)).lim))

end CubicMin
