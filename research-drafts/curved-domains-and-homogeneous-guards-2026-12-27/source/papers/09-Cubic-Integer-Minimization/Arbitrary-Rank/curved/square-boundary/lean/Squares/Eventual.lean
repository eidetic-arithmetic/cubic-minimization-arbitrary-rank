import Squares.Reduction
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
Explicit sign bounds for integer polynomials, followed by the weight
axioms for an eventually nonnegative polynomial quadratic form.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter

def cutoff (p : ℤ[X]) := (∑ i ∈ Finset.range p.natDegree, |p.coeff i|) + 1

theorem cutoff_pos (p : ℤ[X]) : 1 ≤ cutoff p := by
  unfold cutoff
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => abs_nonneg _)

theorem sign_at {p : ℤ[X]} (hp : 0 < p.leadingCoeff) {x : ℤ} (hx : cutoff p ≤ x) :
    0 < eval x p := by
  have one := (cutoff_pos p).trans hx
  have pos : 0 < x := one
  have lead : 1 ≤ p.coeff p.natDegree := hp
  rw [eval_eq_sum_range, Finset.sum_range_succ]
  by_cases h0 : p.natDegree = 0
  · rw [h0] at lead ⊢
    simpa using (show 0 < p.coeff 0 from lead)
  have low : |∑ i ∈ Finset.range p.natDegree, p.coeff i*x^i| < x^p.natDegree := by
    calc
      _ ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i*x^i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ i ∈ Finset.range p.natDegree, |p.coeff i|) * x^(p.natDegree-1) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (pow_nonneg pos.le i)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ one (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))) (abs_nonneg _)
      _ < x*x^(p.natDegree-1) := mul_lt_mul_of_pos_right hx (pow_pos pos _)
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [add_comm]
  exact neg_lt_iff_pos_add.mp ((neg_le_abs _).trans_lt
    (low.trans_le (le_mul_of_one_le_left (pow_nonneg pos.le _) lead)))

theorem eventually_pos {p : ℤ[X]} (hp : 0 < p.leadingCoeff) : ∀ᶠ x in atTop, 0 < eval x p :=
  eventually_atTop.mpr ⟨cutoff p,fun _ hx => sign_at hp hx⟩

theorem leading_pos {p : ℤ[X]} (hp : p ≠ 0) (h : ∀ᶠ x in atTop, 0 ≤ eval x p) :
    0 < p.leadingCoeff := by
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with hn | ha
  · have hn' : 0 < (-p).leadingCoeff := by rw [leadingCoeff_neg]; omega
    obtain ⟨x,hx,hnx⟩ := (h.and (eventually_pos hn')).exists
    rw [eval_neg] at hnx
    omega
  · exact ha

def width (p : ℤ[X]) := if p = 0 then 0 else p.natDegree+1

@[simp] theorem width_zero : width 0 = 0 := by simp [width]

theorem width_of_ne {p : ℤ[X]} (hp : p ≠ 0) : width p = p.natDegree+1 := by
  simp [width,hp]

@[simp] theorem width_eq {p : ℤ[X]} : width p = 0 ↔ p = 0 := by
  by_cases h : p = 0 <;> simp [width,h]

theorem width_le {p q : ℤ[X]} (hp : ∀ᶠ x in atTop, 0 ≤ eval x p)
    (hle : ∀ᶠ x in atTop, eval x p ≤ eval x q) : width p ≤ width q := by
  by_cases hn : p = 0
  · simp [hn]
  have a := leading_pos hn hp
  have nq : q ≠ 0 := by
    rintro rfl
    obtain ⟨x,hx,h⟩ := (hle.and (eventually_pos a)).exists
    rw [eval_zero] at hx
    omega
  rw [width_of_ne hn,width_of_ne nq]
  by_contra! h
  have h' : 0 < (p-q).leadingCoeff := by
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree (by omega : q.natDegree < p.natDegree))]
    exact a
  obtain ⟨x,hx,hsub⟩ := (hle.and (eventually_pos h')).exists
  rw [eval_sub] at hsub
  omega

theorem width_add (p q : ℤ[X]) : width (p+q) ≤ max (width p) (width q) := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  rw [width_of_ne hp,width_of_ne hq]
  unfold width
  have := natDegree_add_le p q
  split <;> omega

theorem width_square {p q : ℤ[X]} (hp : p ≠ 0) :
    width (p^2*q) = if width q = 0 then 0 else width q + 2*p.natDegree := by
  by_cases hq : q = 0
  · simp [hq]
  rw [width_of_ne (mul_ne_zero (pow_ne_zero _ hp) hq), width_of_ne hq,
    natDegree_mul (pow_ne_zero _ hp) hq, natDegree_pow]
  simp
  omega

variable {W : Type} [AddCommGroup W] [Module ℤ[X] W]

structure PositiveFamily (W : Type) [AddCommGroup W] [Module ℤ[X] W] where
  Q : W → ℤ[X]
  zero : Q 0 = 0
  scaling : ∀ (a : ℤ[X]) (v : W), Q (a • v) = a^2 * Q v
  parallelogram : ∀ u v, Q (u+v) + Q (u-v) = (Q u + Q v) + (Q u + Q v)
  nonnegative : ∀ v, ∀ᶠ x in atTop, 0 ≤ eval x (Q v)

def PositiveFamily.size (F : PositiveFamily W) : Size W where
  h v := width (F.Q v)
  zero := by rw [F.zero,width_zero]
  scale a v ha := by rw [F.scaling, width_square ha]
  add u v := by
    have cmp : ∀ᶠ x in atTop, eval x (F.Q (u+v)) ≤
        eval x ((F.Q u+F.Q v)+(F.Q u+F.Q v)) := by
      rw [← F.parallelogram]
      exact (F.nonnegative (u-v)).mono (by
        intro x hx; rw [eval_add]; exact le_add_of_nonneg_right hx)
    apply (width_le (F.nonnegative _) cmp).trans
    exact (width_add _ _).trans (max_le (width_add _ _) (width_add _ _))

end Squares.One
