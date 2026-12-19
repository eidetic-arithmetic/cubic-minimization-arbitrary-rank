import CubicLogMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Invert and round a real logarithm matrix. A single integer bound
works for every positive standard request. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Hyperreal ArchimedeanClass
variable {β : Type}

def expV (v : β → ℝ) : Space β := fun i => ↑(Real.exp (v i))
theorem expV_std (v : β → ℝ) : StdV (expV v) := fun _ => Std.real _
theorem expV_pos (v : β → ℝ) (i) : 0 < expV v i := coe_pos.mpr (Real.exp_pos _)
theorem expV_zero : expV (0 : β → ℝ) = 1 := by ext; simp [expV]
theorem expV_add (v w : β → ℝ) : expV (v+w) = expV v * expV w := by
  funext i
  rw [Pi.mul_apply,expV,expV,expV,Pi.add_apply,Real.exp_add,coe_mul]

variable [Fintype β] {M : β → β → ℝ}

def logBound (M : β → β → ℝ) : ℝ := ∑ k, ∑ i, |M k i|

theorem round_error (M : β → β → ℝ) (x : β → ℝ) (k) :
    |logMap M (fun i => (⌊x i⌋ : ℝ)) k - logMap M x k| ≤ logBound M := by
  rw [logMap_apply,logMap_apply,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ i, |M k i|) ?_ ?_)
  · apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub,abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ?_)
    constructor <;> linarith only [Int.floor_le (x i),Int.lt_floor_add_one (x i)]
  · exact Finset.single_le_sum (f := fun j => ∑ i, |M j i|)
      (fun j _ => Finset.sum_nonneg (fun i _ => abs_nonneg _)) (Finset.mem_univ k)

theorem log_cover (hm : Function.Surjective (logMap M)) :
    ∃ C : ℕ, ∀ ⦃r : Space β⦄, StdV r → (∀ i, 0 < r i) →
      ∃ z : β → ℤ, Cover.Approx C r (expV (logMap M (fun i => ↑(z i)))) := by
  obtain ⟨C,hC⟩ := exists_nat_gt (Real.exp (logBound M))
  refine ⟨C,?_⟩
  intro r hr hp
  let s := fun k => stdPart (r k)
  have he (k) : (s k : ℝ*) = r k := hr k
  have hs (k) : 0 < s k := coe_pos.mp ((he k).symm ▸ hp k : 0 < (s k : ℝ*))
  obtain ⟨x,hx⟩ := hm (fun k => -Real.log (s k))
  refine ⟨fun i => ⌊x i⌋,fun k => ?_⟩
  have hd := abs_le.mp (round_error M x k)
  rw [hx,sub_neg_eq_add,add_comm] at hd
  have hu := (Real.exp_le_exp.mpr hd.2).trans hC.le
  have hl := Real.exp_le_exp.mpr hd.1
  rw [Real.exp_neg] at hl
  have hv := (inv_le_iff_one_le_mul₀' (Real.exp_pos (logBound M))).mp hl
  have hv' := hv.trans (mul_le_mul_of_nonneg_right hC.le (Real.exp_pos _).le)
  rw [Real.exp_add,Real.exp_log (hs k)] at hu hv'
  rw [mul_comm] at hv'
  have hc : ((C : ℝ) : ℝ*) = (C : ℝ*) := map_natCast coeRingHom C
  rw [← he k,expV,← coe_mul,← hc,← coe_mul,← coe_one,coe_le_coe,coe_le_coe]
  exact ⟨hu,hv'⟩

#print axioms log_cover
end CubicMin
