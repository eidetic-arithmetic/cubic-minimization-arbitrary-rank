import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightFit

/-! Unconditional simultaneous realization of all linear constraints at the exact target norm. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard CubicMin.Hard.Trip Real


namespace Stack

/-- Any sufficiently large and sufficiently accurate top pair can be completed below. -/
theorem completion (R : Roots) (j m : ℕ) :
    ∃ (P : ℕ) (ε K : ℝ), 0 < ε ∧ 1 ≤ K ∧
      ∀ n k : ℕ, P ≤ n → P ≤ k → period j ∣ n → |n*R.a-k*R.b| < ε →
      ∃ s : Stack m, s.rows j ∧ s.value j = 2*(m:ℤ)+1 ∧ s.head j = power n ∧
        (s.X j:ℝ) ≤ K*(s.prev j:ℝ) := by
  have hd : 0 < period j := by unfold period; positivity
  obtain ⟨P₀,hP₀⟩ := big_step R.a_pos
  induction m with
  | zero =>
    refine ⟨P₀,1,1,by norm_num,le_rfl,?_⟩
    intro n k hn _ hn' _
    obtain ⟨w,hw⟩ := (realized j n).mpr hn'
    have htrace : (16:ℝ) ≤ traceA (power n) := by
      linarith [hP₀ n hn, (abs_le.mp (R.trace_first n)).1]
    have ht : 16 ≤ traceA (power n) := by exact_mod_cast htrace
    refine ⟨.base w,?_,?_,hw,?_⟩
    · rw [rows,hw]
      exact ⟨(power_data n).1,ht⟩
    · simp only [value,hw,(power_data n).2,Nat.cast_zero,mul_zero,zero_add]
    · rw [one_mul]
      exact le_rfl
  | succ m ih =>
    obtain ⟨P,ε,K,he,hk,ih⟩ := ih
    obtain ⟨u,v,hu,hu',_,huv⟩ :=
      close R.a_pos R.b_pos (show 0 < ε/2 by positivity) P₀ (period j) hd
    let F := exp (u*R.a)
    have hf : 20 ≤ F := hP₀ u hu'.le
    have hF : 0 < F := exp_pos _
    have hK : 0 < K := by linarith
    let η := min (ε/2) (min (1/2) (1/(16*F*K)))
    have hη : 0 < η := by unfold η; positivity
    refine ⟨P+u+v,η,4*F,hη,by linarith,?_⟩
    intro n k hn hk' hn' hnk
    have hu₀ : u ≤ n := by omega
    have hv₀ : v ≤ k := by omega
    have hd' : period j ∣ n-u := Nat.dvd_sub hn' hu
    have herr : |((n-u:ℕ):ℝ)*R.a-((k-v:ℕ):ℝ)*R.b| < ε := by
      rw [Nat.cast_sub hu₀,Nat.cast_sub hv₀]
      have hnk' := abs_lt.mp (lt_of_lt_of_le hnk (min_le_left _ _))
      have huv' := abs_lt.mp huv
      apply abs_lt.mpr
      constructor <;> linarith
    obtain ⟨s,hs,hc,ht,hw⟩ := ih (n-u) (k-v) (by omega) (by omega) hd' herr
    have hx := R.trace_first n
    have ha := R.trace_first (n-u)
    rw [← ht] at ha
    change |(s.X j:ℝ)-_| ≤ _ at ha
    have hη' := (le_min_iff.mp (le_min_iff.mp (le_refl η)).2)
    have hpair := exp_near hη'.1 hnk.le
    have hprod : exp (n*R.a) = exp (((n-u:ℕ):ℝ)*R.a)*F := by
      unfold F
      rw [← exp_add,Nat.cast_sub hu₀]
      congr 1
      ring
    rw [hprod] at hx hpair
    obtain ⟨h₁,h₂,h₃⟩ := fit (by exact_mod_cast (bounds hs).1 : (16:ℝ) ≤ s.prev j)
      (by exact_mod_cast (bounds hs).2) hw hk hf ha hx (R.trace_second k) hpair hη'.2
    obtain ⟨w,eq⟩ := (realized j n).mpr hn'
    refine ⟨.put w (Second.power k) s, ?_, ?_,eq,?_⟩
    · rw [rows,eq]
      exact ⟨hs,(power_data n).1,(Second.power_data k).1,by exact_mod_cast h₁,
        by exact_mod_cast h₂⟩
    · rw [value,eq,hc,(power_data n).2,(Second.power_data k).2]
      omega
    · change (traceA (first j w):ℝ) ≤ 4*F*(s.X j:ℝ)
      rw [eq]
      exact h₃

theorem minimum (j m : ℕ) : ∃ s : Stack m, s.rows j ∧ s.value j = 2*(m:ℤ)+1 ∧
    ∀ t : Stack m, t.rows j → s.value j ≤ t.value j := by
  obtain ⟨R⟩ := roots_exist
  obtain ⟨P,ε,K,he,_,hp⟩ := completion R j m
  obtain ⟨n,k,hd,hn,hk,hr⟩ :=
    close R.a_pos R.b_pos he P (period j) (by unfold period; positivity)
  obtain ⟨s,hs,hc,_⟩ := hp n k hn.le hk.le hd hr
  exact ⟨s,hs,hc,fun t ht => hc.symm ▸ price ht⟩

end Stack

end CubicMin.Height
