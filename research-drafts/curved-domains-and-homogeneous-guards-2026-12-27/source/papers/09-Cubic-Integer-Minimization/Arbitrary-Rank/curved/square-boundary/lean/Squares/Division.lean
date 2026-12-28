import Squares.Window
import Mathlib.Algebra.Polynomial.CancelLeads

/-!
Integer pseudo-division and sign stabilization for rational functions.
The quotient is represented by one polynomial and a positive integer.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter

variable {q : ℤ[X]}

theorem pseudo_raw (hq : q ≠ 0) (p : ℤ[X]) :
    ∃ (d : ℤ) (a r : ℤ[X]), d ≠ 0 ∧ C d * p = a*q + r ∧
      (r = 0 ∨ r.natDegree < q.natDegree) := by
  have l := leadingCoeff_ne_zero.mpr hq
  by_cases h0 : q.natDegree = 0
  · refine ⟨q.leadingCoeff,p,0,l,?_,Or.inl rfl⟩
    have eq : q = C q.leadingCoeff := by
      unfold leadingCoeff
      rw [h0]
      exact eq_C_of_natDegree_eq_zero h0
    rw [add_zero,← eq,mul_comm]
  induction p using WellFounded.induction (measure (fun p : ℤ[X] => p.natDegree)).wf with
  | h p ih =>
    rcases lt_or_ge p.natDegree q.natDegree with low|high
    · exact ⟨1,0,p,by decide,by simp,Or.inr low⟩
    have d := natDegree_cancelLeads_lt_of_natDegree_le_natDegree high (by omega)
    obtain ⟨e,a,r,he,hr,hsmall⟩ := ih _ d
    refine ⟨e*q.leadingCoeff, a+C e*C p.leadingCoeff*X^(p.natDegree-q.natDegree),r,
      mul_ne_zero he l,?_,hsmall⟩
    rw [cancelLeads, Nat.sub_eq_zero_of_le high, pow_zero, mul_one] at hr
    rw [map_mul]
    linear_combination hr

structure Division (p q : ℤ[X]) where
  d : ℤ
  a : ℤ[X]
  r : ℤ[X]
  pos : 0 < d
  eq : C d * p = a*q + r
  small : r = 0 ∨ r.natDegree < q.natDegree

theorem divide (hq : q ≠ 0) (p : ℤ[X]) : Nonempty (Division p q) := by
  obtain ⟨d,a,r,hd,e,s⟩ := pseudo_raw hq p
  rcases lt_or_gt_of_ne hd with h | h
  · refine ⟨⟨-d,-a,-r,neg_pos.mpr h,?_,by simpa using s⟩⟩
    rw [map_neg,neg_mul,neg_mul,e,neg_add]
  exact ⟨⟨d,a,r,h,e,s⟩⟩

def fracEval (p q : ℤ[X]) (x : ℤ) : ℚ :=
  (↑(eval x p : ℤ) : ℚ) / ↑(eval x q : ℤ)

theorem eventually_ne (hq : q ≠ 0) : ∀ᶠ x in atTop, eval x q ≠ 0 := by
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hq) with hn | hp
  · have h : 0 < (-q).leadingCoeff := by rwa [leadingCoeff_neg,neg_pos]
    exact (eventually_pos h).mono fun _ hx => by
      rw [eval_neg,neg_pos] at hx
      exact hx.ne
  exact (eventually_pos hp).mono fun _ hx => hx.ne'

theorem eventually_negative (p : ℤ[X]) :
    ∃ b : Bool, ∀ᶠ x in atTop, (eval x p < 0 ↔ b = true) := by
  by_cases h : p = 0
  · exact ⟨false,Eventually.of_forall fun x => by simp [h]⟩
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr h) with hn | hp
  · have h' : 0 < (-p).leadingCoeff := by rwa [leadingCoeff_neg,neg_pos]
    exact ⟨true,(eventually_pos h').mono fun _ hx => by simpa using hx⟩
  exact ⟨false,(eventually_pos hp).mono fun _ hx => by simp [hx.not_gt]⟩

theorem frac_sign (p q : ℤ[X]) :
    ∃ b : Bool, ∀ᶠ x in atTop, (fracEval p q x < 0 ↔ b = true) := by
  obtain ⟨b,h⟩ := eventually_negative (p*q)
  refine ⟨b,h.mono fun x hx => Iff.trans ?_ hx⟩
  unfold fracEval
  rw [eval_mul]
  have hj : (↑(eval x p : ℤ) : ℚ) * ↑(eval x q : ℤ) < 0 ↔
      eval x p * eval x q < 0 := by exact_mod_cast Iff.rfl
  rw [← hj,div_neg_iff,mul_neg_iff]

variable {p : ℤ[X]}

theorem Division.identity (D : Division p q) (x : ℤ) (hx : eval x q ≠ 0) :
    (D.d : ℚ) * fracEval p q x = ↑(eval x D.a : ℤ) + fracEval D.r q x := by
  have h := congrArg (eval x) D.eq
  rw [eval_mul,eval_C,eval_add,eval_mul] at h
  have nq : (↑(eval x q : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hx
  unfold fracEval
  field_simp
  rw [mul_comm (eval x D.a)] at h
  exact_mod_cast h

theorem Division.proper (D : Division p q) (hq : q ≠ 0) :
    ∀ᶠ x in atTop, |fracEval D.r q x| < 1 := by
  rcases D.small with h|h
  · exact Eventually.of_forall fun x => by simp [h,fracEval]
  filter_upwards [small_ratio h 1,eventually_ne hq] with x hx hn
  rw [one_mul] at hx
  unfold fracEval
  rw [abs_div,div_lt_iff₀ (abs_pos.mpr (by exact_mod_cast hn)),one_mul]
  exact_mod_cast hx

end Squares.One
