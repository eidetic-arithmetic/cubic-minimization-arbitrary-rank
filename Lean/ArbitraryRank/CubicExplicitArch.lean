import CubicExplicitBases
import CubicExplicitApply

/-! An explicit rational equation from an archimedean product inequality over a normal field. Each place uses the inverse conjugate of the chosen basis. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Fintype (card)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]


def archCost (H m n : ℕ) := H + m + n + H*m
def archLimit (H m n : ℕ) := rowLimit H m (cut (archCost H m n))

theorem arch_short [Normal ℚ K] (A : EffectiveSubspace.Statement) {H n : ℕ} (h : Data K H)
    (h₂ : 2 ≤ card ι) {P Q : ι → ι → K} (hp : Twin P Q)
    (hc : ∀ (σ : K ≃ₐ[ℚ] K) i j, logHeight₁ (σ (P i j)) ≤ H)
    (w : InfinitePlace K) {z : ι → ℤ} (hz : z ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) (hz' : ∀ i, |(z i:ℝ)| ≤ B)
    (he : (∏ i, w (P i ⬝ᵥ intVec K z))^(n+1) * B ≤ 1) :
    Short z (archLimit H (card ι) n) := by
  let b := archCost H (card ι) n
  choose σ hσ using conjugate w
  let L : InfinitePlace K × ι → ι → K := fun t => σ t.1 ∘ P t.2
  let u := fun (v : InfinitePlace K) (i : ι) => (v,i)
  let f := fun (_ : FinitePlace K) (i : ι) => (w,i)
  have hd := (place_count K).trans h.deg
  have hb : H ≤ b := by unfold b archCost;omega
  have hL : card (InfinitePlace K × ι) ≤ b := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ hd).trans (Nat.le_add_left ..)
  have hh (t : InfinitePlace K × ι) : ∑ i, logHeight₁ (L t i) ≤ b := by
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc (σ t.1) t.2 i)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] at ht
    refine ht.trans ?_
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.le_add_left ..)
  have hl (v) : LinearIndependent K (L ∘ u v) := (hp.map (σ v)).li
  have hx := int_ne (K := K) hz
  have h₁ := finite_small z hx
  have h₂' := local_bound hx hz'
  have hr : raw ∅ L u f (intVec K z) =
      (∏ i, w (P i ⬝ᵥ intVec K z))^(finrank ℚ K) := by
    rw [raw,Finset.prod_empty,mul_one,← InfinitePlace.sum_mult_eq,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun v _ => congrArg (fun a : ℝ => a^v.mult)
      (Finset.prod_congr rfl fun i _ => by unfold L u;dsimp only;rw [twist_dot,hσ])
  have ht : raw ∅ L u f (intVec K z) ≤ Real.exp (-(1/((n:ℝ)+1)) * logHeight (intVec K z)) := by
    rw [hr]
    exact height_product (Finset.prod_nonneg fun _ _ => w.val.nonneg _) hB (h₁.trans h₂') he
  rcases apply_bound A (h.mono hb) (n := n) (by unfold b archCost;omega)
    (by unfold b archCost;omega) hL h₂ L hh ∅ (by simp [price]) u f hl
    (fun _ hv => False.elim (Finset.notMem_empty _ hv)) _ hx (normalized ∅ _ h₁ ht)
      with hsmall|⟨y,hy,hyx,hy'⟩
  · exact short_x h.deg h₂ hx rfl hsmall
  exact short_y h.deg hy hyx hy'

#print axioms arch_short
end CubicMin.Explicit
