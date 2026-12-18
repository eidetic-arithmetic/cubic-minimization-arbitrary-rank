import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardSphere

/-! The missing quartic is exactly the previous squared norm defect. An integral estimate propagates the cost over the whole box. -/

set_option autoImplicit false
namespace CubicMin.Hard
namespace Sphere

variable {i : ℕ}

def inner (v w : Row i) : ℤ := ∑ k, wt i k * v k * w k
def error (t : ℤ) (v : Row i) (w : Row (i+1)) : ℤ :=
  energy (i := i+1) (fun k => t*w k - double v k)
def defect (t : ℤ) (v : Row i) : ℤ := energy v - t^2

def price (t : ℤ) (v : Row i) (w : Row (i+1)) : ℤ :=
  t*energy w - 2*inner w (double v) + 2*t*energy v - t^3

theorem cauchy (v w : Row i) : inner v w ^ 2 ≤ energy v * energy w := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun k _ => term_nonneg v k) (fun k _ => term_nonneg w k) ?_
  intro k _
  exact le_of_eq (by ring)

theorem error_nonneg (t : ℤ) (v : Row i) (w : Row (i+1)) : 0 ≤ error t v w :=
  energy_nonneg (i := i+1) _

theorem error_zero {t : ℤ} {v : Row i} {w : Row (i+1)} :
    error t v w = 0 ↔ ∀ k, t * w k = double v k := by
  constructor
  · intro he k
    have := energy_entry (i := i+1) (fun j => t*w j - double v j) k
    unfold error at he
    nlinarith
  · intro he
    simp [error, he, energy]

theorem price_eq (t : ℤ) (v : Row i) (w : Row (i+1)) :
    t*price t v w = error t v w - defect t v ^ 2 := by
  have he : error t v w = t^2*energy w - 2*t*inner w (double v) + energy (double v) := by
    simp only [error, energy, inner, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [he, energy_double]
  unfold price defect
  ring

theorem defect_id (t : ℤ) (v : Row i) (w : Row (i+1)) :
    t^2 * defect t w =
      inner (i := i+1) (fun k => t*w k - double v k) (fun k => t*w k + double v k) +
      defect t v * (energy v + t^2) := by
  have he : inner (i := i+1) (fun k => t*w k - double v k)
      (fun k => t*w k + double v k) = t^2 * energy w - energy (double v) := by
    simp only [inner, energy, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [he, energy_double]
  unfold defect
  ring

theorem plus_energy (t : ℤ) (v : Row i) (w : Row (i+1)) :
    energy (i := i+1) (fun k => t*w k + double v k) ≤
      2*t^2*energy w + 2*energy v ^ 2 := by
  rw [← energy_double]
  simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have hp : 0 ≤ wt (i+1) k := le_trans (by decide) (wt_ge _ _)
  linarith [mul_nonneg hp (sq_nonneg (t*w k - double v k))]

def factor (i : ℕ) : ℤ := 16 * (budget i+1)^2

theorem factor_pos (i : ℕ) : 0 < factor i := by
  have := budget_pos i
  unfold factor
  positivity

theorem estimates {t : ℤ} {v : Row i} {w : Row (i+1)} (hv : box t v) (hw : box t w) :
    (energy v + t^2)^2 ≤ ((budget i+1)^2)*t^4 ∧
    energy (i := i+1) (fun k => t*w k + double v k) ≤ 2*(budget i+1)^2*t^4 := by
  have hb := energy_box hv
  have hc := energy_box hw
  rw [budget_step] at hc
  have hf : energy v + t^2 ≤ (budget i+1)*t^2 := by linarith
  have hh := pow_le_pow_left₀ (add_nonneg (energy_nonneg v) (sq_nonneg _)) hf 2
  constructor
  · convert hh using 1
    ring
  · apply (plus_energy t v w).trans
    have he := pow_le_pow_left₀ (energy_nonneg v) hb 2
    linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg t), show 0 ≤ t^4 by positivity]

theorem propagate {t : ℤ} {v : Row i} {w : Row (i+1)}
    (ht : 0 < t) (hv : box t v) (hw : box t w) :
    2 * defect t w ^ 2 ≤ factor i * (error t v w + defect t v ^ 2) := by
  obtain ⟨h₁,h₂⟩ := estimates hv hw
  let x : Row (i+1) := fun k => t*w k - double v k
  let y : Row (i+1) := fun k => t*w k + double v k
  have hh : inner x y ^ 2 ≤ error t v w * (2*(budget i+1)^2*t^4) :=
    (cauchy x y).trans (mul_le_mul_of_nonneg_left h₂ (energy_nonneg x))
  have he := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (defect t v))
  have he' : t^2 * defect t w = inner x y + defect t v * (energy v + t^2) :=
    defect_id t v w
  apply (mul_le_mul_iff_right₀ (show 0 < t^4 by positivity)).mp
  unfold factor
  have ht2 := congrArg (fun z : ℤ => z^2) he'
  linarith [sq_nonneg (inner x y - defect t v * (energy v + t^2)),
    mul_nonneg (error_nonneg t v w) (show 0 ≤ (budget i+1)^2*t^4 by positivity),
    mul_nonneg (sq_nonneg (defect t v)) (show 0 ≤ (budget i+1)^2*t^4 by positivity)]

end Sphere

end CubicMin.Hard
