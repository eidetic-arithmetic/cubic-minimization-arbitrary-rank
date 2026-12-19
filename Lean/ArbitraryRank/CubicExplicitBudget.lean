import CubicExplicitDictionary

/-! Predetermined costs for the field, the characters, their places, the desired slope and the final list of ratios. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Relation Machine.Powers UnitEstimate Hyperreal
open Fintype (card)
variable {m H : ℕ} {M : Op (Fin m)} {R : PowerRow (Fin m)}
  {E : IntermediateField ℚ Galois.K} [NumberField E]


def slope (H s b : ℕ) := 2*s*H*(b+1)
def budget (H s m b : ℕ) := H+(s+1)+2*(s*(m+1))*H+slope H s b
def exceptions (H s m b : ℕ) := ratios s (budget H s m b) + H + H
def reserve (H s : ℕ) := 1+s*3^H
def exitBox (H s m b : ℕ) := (loss s (budget H s m b) + reserve H s + H)*2*(b+1)

theorem pay {H s m b : ℕ} : H ≤ budget H s m b := by unfold budget;omega
theorem pay_card {H s m b : ℕ} : s+1 ≤ budget H s m b := by unfold budget;omega
theorem pay_slope {H s m b : ℕ} : slope H s b ≤ budget H s m b := Nat.le_add_left ..

theorem Live.sub {ι : Type} {K : Type} [Field K] {x : ι → K} (h : Live x)
    (s : Finset ι) : Live (fun i : s => x i.val) := by
  intro u hu
  have he := h (u.image Subtype.val) (hu.image _)
  rw [Finset.sum_image Subtype.val_injective.injOn] at he
  exact he

namespace Matched
variable (t : Matched E M R H)

theorem term_cost (z : Fin m → ℤ) (i) : logHeight₁ (t.term z i) ≤ H * size z := by
  rw [term,word,size,mul_add,mul_one,Finset.mul_sum]
  apply (logHeight₁_mul_le ..).trans
  refine add_le_add (t.cost _ _) ((logHeight₁_prod_le ..).trans ?_)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [logHeight₁_zpow,Nat.cast_natAbs,Int.cast_abs,mul_comm (H:ℝ)]
  exact mul_le_mul_of_nonneg_left (t.cost _ _) (abs_nonneg _)

theorem prices (b : ℕ) : ∃ T, price T ≤ budget H (card R.I) m b ∧
    ∀ z i, UnitAt T (t.term z i) := by
  let q : R.I × Option (Fin m) → E := fun ij => t.x ij.1 ij.2
  have hc : card (R.I × Option (Fin m)) ≤ card R.I * (m+1) := by
    rw [Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  obtain ⟨T,hT,hp⟩ := shared_limit q (fun _ => t.nz _ _) hc (fun _ => t.cost _ _)
  refine ⟨T,hp.trans ?_,fun z i => ?_⟩
  · have hh : 2*(card R.I*(m+1))*H ≤ budget H (card R.I) m b := by unfold budget; omega
    exact_mod_cast hh
  exact (hT (i,none)).mul (unit_prod _ (fun j => (hT (i,some j)).power (z j)))

theorem near_sum (A : EffectiveSubspace.Statement) (h : Data E H) (b : ℕ)
    {z : Fin m → ℤ} (hl : Live (t.term z)) (s : Finset R.I) {i} (hi : i ∈ s)
    (w : InfinitePlace E) :
    Real.log (w (t.term z i)) ≤ Real.log (w (∑ j ∈ s, t.term z j)) +
      card R.I * ((H:ℝ)*size z) / ((slope H (card R.I) b:ℝ)+1) +
      loss (card R.I) (budget H (card R.I) m b) := by
  obtain ⟨T,hp,hu⟩ := t.prices b
  have hc : card s ≤ card R.I := (Fintype.card_coe s).trans_le (Finset.card_le_univ _)
  have hs := separation A E (card R.I) (h.mono pay) hc
    ((Nat.succ_le_succ hc).trans pay_card) pay_slope hp
    (mul_nonneg (Nat.cast_nonneg H) (pos_size z).le) (hl.sub s)
    (fun j => hu z j.val) (fun j => t.term_cost z j.val) w ⟨i,hi⟩
  rw [Finset.sum_coe_sort] at hs
  exact hs

end Matched

#print axioms Matched.near_sum
end CubicMin.Explicit
