import CubicSlotField

/-! Transfer one field element along the orbit of a marked slot.
Each embedding contributes exponents (2, -1, -1) on the image
block, with 2 on the image slot, and zero off that block. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
open scoped Classical
variable {D : IntermediateField ℚ K} {ι β : Type} {L : Layout ι β} {n : ℤ}

namespace Layout
def wt (L : Layout ι β) (g : G) (i k : β) (j : Fin 3) : ℤ :=
  if twist g (L.part i) = L.part k then
    if twist g (L.slot i 0) = L.slot k j then 2 else -1
  else 0

theorem wt_sum (L : Layout ι β) (g : G) (i k) :
    L.wt g i k 0 + L.wt g i k 1 + L.wt g i k 2 = 0 := by
  by_cases h : twist g (L.part i) = L.part k
  · obtain ⟨r,hr,hq⟩ := L.stable g i
    obtain rfl := L.distinct (hr.symm.trans h)
    obtain ⟨j,hj⟩ := hq 0
    simp only [wt,hr,ite_true,hj,(L.separate _).eq_iff]
    exact (show ∀ a : Fin 3, (if a = 0 then (2:ℤ) else -1) +
      (if a = 1 then 2 else -1) + (if a = 2 then 2 else -1) = 0 by decide) j
  · simp [wt,h]

theorem wt_congr {x : K} (h : Congruent n x ∧ Congruent n x⁻¹) (L : Layout ι β)
    (g : G) (i k j) : Congruent n (x ^ L.wt g i k j) := by
  unfold wt
  split
  · split
    · rw [zpow_ofNat, sq]
      exact h.1.mul h.1
    · rw [zpow_neg_one];exact h.2
  · rw [zpow_zero];exact Congruent.one

variable [FiniteDimensional ℚ D]

def orbitUnit (L : Layout ι β) (u : D) (i : β) : Scalars β :=
  fun k j => ∏ σ : Emb D, (σ u) ^ L.wt (liftEmb σ) i k j

theorem orbit_ne {u : D} (hu : u ≠ 0) (L : Layout ι β) (i k j) : L.orbitUnit u i k j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun σ _ => zpow_ne_zero _ ((map_ne_zero σ).mpr hu)

theorem orbit_congr {u : D} (hu : ∀ σ : Emb D, Congruent n (σ u) ∧ Congruent n (σ u)⁻¹)
    (L : Layout ι β) (i k j) : Congruent n (L.orbitUnit u i k j) :=
  Congruent.prod fun σ _ => L.wt_congr (hu σ) _ i k j

theorem orbit_inv (L : Layout ι β) (u : D) (i k j) :
    L.orbitUnit u⁻¹ i k j = (L.orbitUnit u i k j)⁻¹ := by
  simp only [orbitUnit,map_inv₀,inv_zpow,Finset.prod_inv_distrib]

theorem Over.orbit_eq [Fintype ι] (h : L.Over D) (u : D) (i) :
    L.Equivariant (L.orbitUnit u i) := by
  intro g k j k' j' hp hs
  rw [orbitUnit,orbitUnit,map_prod]
  refine Fintype.prod_equiv (post g) _ _ fun σ => ?_
  rw [map_zpow₀,post_apply]
  simp only [wt,h.post_part,h.post_slot,← hp,← hs,(twist_inj g).eq_iff]

theorem Over.orbit_norm [Fintype ι] (h : L.Over D) {u : D} (hu : u ≠ 0) (i) :
    L.NormOne (L.orbitUnit u i) := by
  refine ⟨h.orbit_eq u i,fun k => ?_⟩
  simp only [orbitUnit,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro σ _
  have hz := (map_ne_zero σ).mpr hu
  rw [← zpow_add₀ hz,← zpow_add₀ hz,wt_sum,zpow_zero]

end Layout
#print axioms Layout.Over.orbit_norm
end CubicMin.Galois
