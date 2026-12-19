import CubicPowerCover
import CubicCharacters

/-! Enclose every logarithm by real-order tests on the positive t-th root. The enclosure shrinks at rate 1/t. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {t : ℕ} {X u x y : ℝ*}

def upper (t : ℕ) (u : ℝ*) : ℝ* := t * (u-1)
def Interval (t : ℕ) (X u x : ℝ*) :=
  0 < u ∧ u^t = X ∧ -upper t u⁻¹ ≤ x ∧ x ≤ upper t u

theorem true_interval (ht : 0 < t) (x : ℝ*) :
    Interval t (exponential x) (exponential (x / t)) x := by
  have hp : (0:ℝ*) < t := Nat.cast_pos.mpr ht
  have he : x / (t : ℝ*) * t = x := div_mul_cancel₀ _ hp.ne'
  refine ⟨exponential_pos _,?_,?_,?_⟩
  · have hw := exponential_int (x / t) t
    rw [Int.cast_natCast,zpow_natCast,he] at hw
    exact hw.symm
  · rw [← exponential_neg,upper,mul_comm]
    have h := mul_le_mul_of_nonneg_right (exponential_bound (-(x / (t : ℝ*)))) hp.le
    linarith
  · rw [upper,mul_comm]
    have h := mul_le_mul_of_nonneg_right (exponential_bound (x / (t : ℝ*))) hp.le
    linarith

theorem above (t : ℕ) (hu : 0 < u) : upper t u ≤ u^t := by
  have h := one_add_mul_le_pow (a := u-1) (by linarith) t
  rw [add_sub_cancel] at h
  unfold upper
  linarith

theorem Interval.width (h : Interval t X u x) :
    (upper t u + upper t u⁻¹) * t ≤ (X + X⁻¹)^2 := by
  have hu := h.1
  have hp := inv_pos.mpr hu
  have ht := pow_pos hu t
  have ht' := inv_pos.mpr ht
  have hi : |upper t u| ≤ X + X⁻¹ ∧ |upper t u⁻¹| ≤ X + X⁻¹ := by
    have ha := above t hu
    have hb := above t hp
    rw [inv_pow] at hb
    rw [← h.2.1,abs_le,abs_le]
    obtain ⟨hl,hr⟩ := h.2.2
    constructor <;> constructor <;> linarith
  have hprod := mul_le_mul hi.1 hi.2 (abs_nonneg _) ((abs_nonneg _).trans hi.1)
  rw [← abs_mul,← sq] at hprod
  have he : (upper t u + upper t u⁻¹) * t = -(upper t u * upper t u⁻¹) := by
    unfold upper
    linear_combination (t : ℝ*)^2 * (mul_inv_cancel₀ hu.ne')
  rw [he]
  exact (neg_le_abs _).trans hprod

theorem Interval.close (h : Interval t X u x) (hy : -upper t u⁻¹ ≤ y ∧ y ≤ upper t u)
    {r : ℝ*} (ht : 0 < t) (hr : (X+X⁻¹)^2 ≤ r * t) : |x-y| ≤ r := by
  have hw := le_of_mul_le_mul_right (h.width.trans hr) (Nat.cast_pos.mpr ht)
  obtain ⟨hl,hu⟩ := h.2.2
  rw [abs_le]
  constructor <;> linarith

#print axioms true_interval
#print axioms Interval.width
#print axioms Interval.close
end CubicMin.Machine.Powers
