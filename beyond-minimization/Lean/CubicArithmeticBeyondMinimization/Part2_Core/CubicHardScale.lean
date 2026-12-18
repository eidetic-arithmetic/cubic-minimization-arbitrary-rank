import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardGap

/-! A cubic scaling relation on integers. The displayed powers occur in the proof only. -/

set_option autoImplicit false
namespace CubicMin.Hard
namespace Sphere

abbrev Table := (i : ℕ) → Row i

def prior : ℕ → ℤ
  | 0 => 1
  | i+1 => factor i

theorem prior_pos (j : ℕ) : 0 < prior j := by
  cases j with
  | zero => exact one_pos
  | succ j => exact factor_pos j

def cost (t : ℤ) (v : Table) : ℕ → ℤ
  | 0 => 0
  | i+1 => prior i * cost t v i + price t (v i) (v (i+1))

def fits (t : ℤ) (v : Table) (j : ℕ) : Prop :=
  (∀ k, 2*v 0 k = t) ∧ ∀ i ≤ j, box t (v i)

theorem fits.first {t : ℤ} {v : Table} {j : ℕ} (hf : fits t v j) {i : ℕ}
    (hi : i ≤ j) : fits t v i := ⟨hf.1, fun k h => hf.2 k (h.trans hi)⟩

theorem start_defect {t : ℤ} {v : Table} {j : ℕ} (hf : fits t v j) :
    defect t (v 0) = 0 := by
  have h0 := hf.1 none
  have h1 := hf.1 (some 0)
  simp [defect, energy, Fintype.sum_option, wt, weight]
  linarith [congrArg (fun z : ℤ => z^2) h0, congrArg (fun z : ℤ => z^2) h1]

theorem cost_step {j : ℕ} {t : ℤ} {v : Table} (hf : fits t v j)
    (ht : 0 < t) : 2*defect t (v j)^2 ≤ prior j * (t*cost t v j) := by
  induction j with
  | zero => simp [start_defect hf, cost]
  | succ j ih =>
    have hp := propagate ht (hf.2 j (by omega)) (hf.2 (j+1) le_rfl)
    have hu := ih (hf.first (by omega))
    rw [prior, cost, mul_add, price_eq]
    apply hp.trans
    exact mul_le_mul_of_nonneg_left (by linarith) (factor_pos _).le

theorem fits.row_zero {v : Table} {j : ℕ} (hf : fits 0 v j)
    (i : ℕ) (hi : i ≤ j) (k : Slot i) : v i k = 0 := by
  have := hf.2 i hi k
  omega

theorem cost_nonneg {j : ℕ} {t : ℤ} {v : Table} (hf : fits t v j) (ht : 0 ≤ t) :
    0 ≤ cost t v j := by
  rcases ht.eq_or_lt with rfl|h
  · suffices cost 0 v j = 0 by omega
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [cost, ih (hf.first (by omega))]
      simp [price, inner, hf.row_zero _ (le_rfl : j+1 ≤ j+1)]
  · have hu := cost_step hf h
    have hp : 0 ≤ prior j * (t*cost t v j) := (by positivity : 0 ≤ 2*defect t (v j)^2).trans hu
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hp (prior_pos j)) h

theorem scale_sound {j : ℕ} {t : ℤ} {v : Table} (hf : fits t v j)
    (ht : 0 ≤ t) (he : cost t v j = 0) : t = big j * v j none := by
  rcases ht.eq_or_lt with rfl|h
  · simp [hf.row_zero j le_rfl]
  induction j with
  | zero => exact (hf.1 none).symm
  | succ j ih =>
    have hf' := hf.first (Nat.le_succ j)
    have hu := cost_step hf' h
    have hp := price_eq t (v j) (v (j+1))
    have hx := error_nonneg t (v j) (v (j+1))
    rw [cost] at he
    have hs := congrArg (fun a => t*a) he
    have hd : defect t (v j) ^ 2 = 0 := by
      linarith [sq_nonneg (defect t (v j))]
    have hy : error t (v j) (v (j+1)) = 0 := by linarith
    have hc : cost t v j = 0 := by
      apply mul_left_cancel₀ (prior_pos j).ne'
      apply mul_left_cancel₀ h.ne'
      linarith
    have hh := ih hf' hc
    have hz := error_zero.mp hy none
    simp only [double] at hz
    apply mul_left_cancel₀ h.ne'
    rw [big_succ]
    calc
      t*t = (big j * v j none)^2 := by rw [← hh, sq]
      _ = _ := by rw [mul_pow, ← hz]; ring

def ideal : (i : ℕ) → Row i
  | 0 => fun _ => 1
  | i+1 => double (ideal i)

theorem ideal_data (i : ℕ) : ideal i none = 1 ∧ energy (ideal i) = big i ^ 2 := by
  induction i with
  | zero => simp [ideal, big, energy, Fintype.sum_option, wt, weight]
  | succ i ih =>
    rw [ideal, energy_double, ih.2, big_succ]
    simp [double, ih.1]

theorem divides_big {i j : ℕ} (h : i ≤ j) : big i ∣ big j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih => rw [big_succ, sq]; exact dvd_mul_of_dvd_left ih _

def idealAt (t : ℤ) : Table := fun i k => (t / big i) * ideal i k

theorem ideal_energy {i : ℕ} {t : ℤ} (hd : big i ∣ t) :
    energy (idealAt t i) = t^2 := by
  unfold idealAt
  rw [energy_scale (ideal i), (ideal_data _).2, ← mul_pow, Int.ediv_mul_cancel hd]

theorem ideal_price {i : ℕ} {t : ℤ} (hd : big (i+1) ∣ t) (ht : 0 < t) :
    price t (idealAt t i) (idealAt t (i+1)) = 0 := by
  have hu := (divides_big (Nat.le_succ i)).trans hd
  have hm : t * (t / big (i+1)) = (t / big i)^2 := by
    apply mul_right_cancel₀ (show (big i)^2 ≠ 0 from pow_ne_zero _ (by have := big_gt i; omega))
    rw [← mul_pow, Int.ediv_mul_cancel hu, mul_assoc, ← big_succ, Int.ediv_mul_cancel hd, sq]
  have he : error t (idealAt t i) (idealAt t (i+1)) = 0 := by
    apply error_zero.mpr
    intro k
    unfold idealAt
    rw [double_scale (ideal i), ← mul_assoc, hm, ideal]
  apply mul_left_cancel₀ ht.ne'
  rw [price_eq, he, defect, ideal_energy hu]
  ring

theorem scale_complete {j : ℕ} {x : ℤ} (hx : 0 ≤ x) :
    ∃ v : Table, fits (big j*x) v j ∧ v j none = x ∧ cost (big j*x) v j = 0 := by
  let t := big j*x
  have hd : big j ∣ t := dvd_mul_right _ _
  have hp : 0 < big j := by have := big_gt j; omega
  have ht : 0 ≤ t := mul_nonneg hp.le hx
  refine ⟨idealAt t, ?_, ?_, ?_⟩
  · constructor
    · intro k
      have hm := (divides_big (Nat.zero_le j)).trans hd
      change big 0 * ((t / big 0)*1) = t
      rw [mul_one, Int.mul_ediv_cancel' hm]
    · exact fun i h => box_of_energy ht (ideal_energy ((divides_big h).trans hd))
  · simp only [idealAt, t, (ideal_data _).1, mul_one, Int.mul_ediv_cancel_left _ hp.ne']
  · change cost t (idealAt t) j = 0
    clear_value t
    clear x hx
    rcases ht.eq_or_lt with h|h
    · subst t
      induction j with
      | zero => rfl
      | succ j ih =>
        have hh : 0 < big j := by have := big_gt j; omega
        rw [cost, ih hh (dvd_zero _)]
        simp [price, inner, idealAt]
    · induction j with
      | zero => rfl
      | succ j ih =>
        have hh : 0 < big j := by have := big_gt j; omega
        rw [cost, ih ((divides_big (Nat.le_succ j)).trans hd) hh, ideal_price hd h]
        ring

end Sphere

end CubicMin.Hard
