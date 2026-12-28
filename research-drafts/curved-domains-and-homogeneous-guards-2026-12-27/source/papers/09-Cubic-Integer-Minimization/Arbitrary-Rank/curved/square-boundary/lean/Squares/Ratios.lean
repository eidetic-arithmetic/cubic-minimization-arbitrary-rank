import Squares.Adjugate

/-!
Effective comparison for integer rational functions. The denominator
may be eventually negative. A strict degree drop controls either side
of an integral breakpoint.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter

variable {p q : ℤ[X]}

theorem compare_at_top (h : p.natDegree ≤ q.natDegree)
    (hc : p.coeff q.natDegree < q.leadingCoeff) :
    ∀ᶠ x in atTop, eval x p < eval x q := by
  have c : 0 < (q-p).coeff q.natDegree := by
    rw [coeff_sub]
    exact sub_pos.mpr hc
  have deg := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_sub_le q p).trans (max_le le_rfl h)) c.ne'
  have l : 0 < (q-p).leadingCoeff := by
    unfold leadingCoeff
    rwa [deg]
  exact (eventually_pos l).mono (fun x hx => by rwa [eval_sub,sub_pos] at hx)

theorem compare_abs_pos (h : p.natDegree ≤ q.natDegree)
    (hc : |p.coeff q.natDegree| < q.leadingCoeff) :
    ∀ᶠ x in atTop, |eval x p| < eval x q := by
  have a := compare_at_top h ((le_abs_self _).trans_lt hc)
  have b := compare_at_top (p := -p) (q := q) (by rwa [natDegree_neg])
    (by rw [coeff_neg]; exact (neg_le_abs _).trans_lt hc)
  filter_upwards [a,b] with x hx hy
  rw [eval_neg] at hy
  exact abs_lt.mpr ⟨neg_lt.mp hy,hx⟩

theorem compare_abs (h : p.natDegree ≤ q.natDegree)
    (hc : |p.coeff q.natDegree| < |q.leadingCoeff|) :
    ∀ᶠ x in atTop, |eval x p| < |eval x q| := by
  by_cases h0 : 0 ≤ q.leadingCoeff
  · rw [abs_of_nonneg h0] at hc
    exact (compare_abs_pos h hc).mono fun _ hx => hx.trans_le (le_abs_self _)
  rw [abs_of_neg (lt_of_not_ge h0)] at hc
  have b := compare_abs_pos (p := p) (q := -q) (by rwa [natDegree_neg])
    (by rwa [natDegree_neg,leadingCoeff_neg])
  exact b.mono fun x hx => by rw [eval_neg] at hx; exact hx.trans_le (neg_le_abs _)

def cap (p q : ℤ[X]) : ℤ := |p.coeff q.natDegree| + 1

theorem cap_pos (p q : ℤ[X]) : 0 < cap p q :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos

theorem bounded_ratio (h : p.natDegree ≤ q.natDegree) (hq : q ≠ 0) :
    ∀ᶠ x in atTop, |eval x p| < cap p q * |eval x q| := by
  have b := cap_pos p q
  have d : (C (cap p q)*q).natDegree = q.natDegree := natDegree_C_mul b.ne'
  have h1 : 1 ≤ |q.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hq)
  have co : |p.coeff (C (cap p q)*q).natDegree| < |(C (cap p q)*q).leadingCoeff| := by
    unfold leadingCoeff
    rw [d, coeff_C_mul,abs_mul,abs_of_pos b]
    exact lt_of_lt_of_le (lt_add_one _) (le_mul_of_one_le_right b.le h1)
  simpa [eval_mul,abs_mul,abs_of_pos b] using
    compare_abs (show p.natDegree ≤ (C (cap p q)*q).natDegree by rwa [d]) co

theorem small_ratio (h : p.natDegree < q.natDegree) (m : ℤ) :
    ∀ᶠ x in atTop, |m * eval x p| < |eval x q| := by
  have d := (natDegree_C_mul_le (a := m) (f := p)).trans_lt h
  have hq : q ≠ 0 := by rintro rfl; simp at h
  have hc : |(C m*p).coeff q.natDegree| < |q.leadingCoeff| := by
    rw [coeff_eq_zero_of_natDegree_lt d,abs_zero]
    exact abs_pos.mpr (leadingCoeff_ne_zero.mpr hq)
  simpa using compare_abs d.le hc

variable {I : Type} [Fintype I] [DecidableEq I] {G : Matrix I I ℤ[X]}

theorem Active.bound (h : Active G) (i : I)
    (hi : ∀ k, (G k k).natDegree ≤ (G i i).natDegree) :
    ∀ᶠ x in atTop, |(∑ k, eval x (G k k)) * eval x (G.adjugate i i)| <
      cap ((∑ k, G k k) * G.adjugate i i) G.det * |eval x G.det| := by
  simpa only [eval_mul,eval_finsetSum] using bounded_ratio (h.max_ratio i hi) h.nonsingular

end Squares.One
