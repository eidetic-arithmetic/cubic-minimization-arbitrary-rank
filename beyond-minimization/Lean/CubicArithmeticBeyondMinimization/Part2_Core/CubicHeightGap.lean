import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightAttain
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightWindow
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightWeak

/-! Removing the common scale in the comparisons forces one further exponential at every pair. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard CubicMin.Hard.Trip Real


private theorem period_price {i n D : ℕ} (hi : D ∣ i) (hn : D ∣ n)
    (h : i ≠ n) {a : ℝ} (ha : 0 < a) : D*a ≤ |n*a-i*a| := by
  have aux (x y : ℕ) (hx : D ∣ x) (hy : D ∣ y) (hz : x < y) :
      (D:ℝ)*a ≤ y*a-x*a := by
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hz) (Nat.dvd_sub hy hx)
    have hcast : (D:ℝ)+x ≤ y := by exact_mod_cast (show D + x ≤ y by omega)
    nlinarith
  rcases lt_or_gt_of_ne h with h'|h'
  · exact (aux _ _ hi hn h').trans (le_abs_self _)
  · have := aux _ _ hn hi h'
    linarith [neg_le_abs (n*a-i*a)]

namespace Stack

variable {j m : ℕ} {R : Roots} {C K t : ℝ}

/-- A bound valid also for a prospective next pair. The zero pair recovers the absolute
size. The current pair plugged into the previous bound gives the intervening gap. -/
def Barrier (R : Roots) (j : ℕ) (K t : ℝ) (s : Stack m) : Prop :=
  ∃ n, s.head j = power n ∧ period j ∣ n ∧
    ∀ i l : ℕ, period j ∣ i → i ≠ n →
      |i*R.a-l*R.b| * (s.X j:ℝ) ≤ 4*(s.prev j:ℝ) →
      K*(tower m t)^150 ≤ |n*R.a-i*R.a|

theorem barrier (hlog : Weak R C) (hc : 1 ≤ C)
    (hk : C*151^150+64 ≤ K) (ht : K+2 ≤ t) (hj : K*t^150 ≤ period j * R.a)
    {s : Stack m} (hr : s.rows j) (hm : s.value j = 2*(m:ℤ)+1) : s.Barrier R j K t := by
  induction s with
  | base w =>
    obtain ⟨hx,hx'⟩ := hr
    have hne : (first j w).a+(first j w).b+(first j w).c ≠ 0 := by
      simp only [traceA,nn] at hx hx'
      omega
    obtain ⟨n,hn⟩ := (classify _ hx hne).2 (by simpa [value] using hm)
    have hd := (realized j n).mp ⟨w,hn⟩
    refine ⟨n,hn,hd,?_⟩
    intro i l hi he _
    exact hj.trans (period_price hi hd he R.a_pos)
  | @put m w y s ih =>
    obtain ⟨hs,n,k,hn,rfl,hd⟩ := exact_put hr hm
    obtain ⟨p,hp,_,ih'⟩ := ih hr.1 hs
    have hwin := hr.2.2.2.2
    have hgt := hr.2.2.2.1
    rw [hn] at hwin hgt
    obtain ⟨hl,hu⟩ := bounds hr.1
    have hprev : (16:ℝ) ≤ s.prev j := by exact_mod_cast hl
    have hsmall : (s.prev j:ℝ) ≤ s.X j := by exact_mod_cast hu
    have hlarge : 8*(s.X j:ℝ) ≤ traceA (power n) := by exact_mod_cast hgt
    have hpair : |(traceA (power n):ℝ)-traceB (Second.power k)| ≤ s.prev j := by
      exact_mod_cast hwin
    have ha := R.trace_first n
    have hb := R.trace_second k
    have hz := R.trace_first p
    rw [← hp] at hz
    change |(s.X j:ℝ)-exp (p*R.a)| ≤ 2 at hz
    have he := window hprev hsmall hlarge ha hb hpair
    have he' : |n*R.a-k*R.b| * (traceA (power n):ℝ) ≤ 4*(s.X j:ℝ) := by linarith
    have hnp : p*R.a < n*R.a :=
      (compare_gap (le_trans hprev hsmall) hlarge ha hz he' he').1
    have hne : n ≠ p := by intro h; subst n; exact lt_irrefl _ hnp
    have hg := ih' n k hd hne
      (by
        have h₀ : (s.X j:ℝ) ≤ traceA (power n) := by linarith
        exact (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)).trans he)
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hnp)] at hg
    refine ⟨n,hn,hd,?_⟩
    intro i l _ hi hh
    change |i*R.a-l*R.b| * (traceA (first j w):ℝ) ≤ 4*(s.X j:ℝ) at hh
    rw [hn] at hh
    have hh' := (compare_gap (le_trans hprev hsmall) hlarge ha hz he' hh).2
    rw [tower]
    exact amplify hc hk (ht.trans (start_le m t)) hg (abs_nonneg _)
      hh' (hlog n k i l hi.symm)

end Stack

end CubicMin.Height
