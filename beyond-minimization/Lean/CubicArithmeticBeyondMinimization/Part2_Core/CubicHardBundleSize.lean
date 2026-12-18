import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardBundle

/-! Explicit resource bounds for the whole expansion of a scaling network. -/

set_option autoImplicit false
namespace CubicMin.Hard



open Sphere

def cells (j : ℕ) := 2*((j+1)*(j+2)+1)
def walls (j : ℕ) := 2*count j + 4

namespace Request

variable {ι κ : Type} (r : Request ι)

theorem aux_bound {j : ℕ} (h : r.depth ≤ j) :
    Fintype.card r.Aux ≤ cells j := by
  simp only [Aux, Fintype.card_prod, Fintype.card_bool, cells]
  exact Nat.mul_le_mul_left 2 ((site_bound _).trans (by gcongr))

theorem block_length (e : ι → κ) (z : r.Aux → κ) {j : ℕ} (h : r.depth ≤ j) :
    (r.block e z).walls.length ≤ walls j := by
  have hb := fitRows_length none (grid r.depth) r.depth
  have hc : count r.depth ≤ count j := by unfold count; gcongr
  simp only [block, List.length_append, widen, List.length_map, cell, eqn,
    List.length_cons, List.length_nil, walls]
  omega

theorem block_small (e : ι → κ) (z : r.Aux → κ) {B : ℤ} (h : 3 ≤ B)
    (hs : r.src.mass + 2 ≤ B) (hd : r.dst.mass + 2 ≤ B) :
    small (r.block e z).walls B := by
  have hb := small_fitRows none (grid r.depth) r.depth h
  simp only [block, small_append, small_widen, cell, small_eqn, Text.mass_rename,
    gap, Text.mass_sub, lin, Text.mass_var]
  exact ⟨⟨⟨hb,hb⟩,hs⟩,hd⟩

theorem block_mass (e : ι → κ) (z : r.Aux → κ) {j : ℕ} (h : r.depth ≤ j) :
    (r.block e z).cost.mass ≤ 2 * limit j := by
  have hb := (mass_allCost none (grid r.depth) r.depth).trans (limit_mono h)
  simp only [block, Text.mass_add, reindex, Text.mass_rename, cell, two_mul]
  exact add_le_add hb hb

end Request

namespace Bundle

variable {ι κ : Type} [Fintype κ] (B : Bundle ι κ)

theorem names_bound [Fintype ι] {j : ℕ} (h : ∀ k, (B.req k).depth ≤ j) :
    Fintype.card B.Names ≤ Fintype.card ι + Fintype.card κ * cells j := by
  simp only [Names, Fintype.card_sum, Fintype.card_sigma]
  refine Nat.add_le_add_left ?_ _
  calc
    _ ≤ ∑ _ : κ, cells j := Finset.sum_le_sum fun k _ => (B.req k).aux_bound (h k)
    _ = _ := by simp

theorem panel_length {j : ℕ} (h : ∀ k, (B.req k).depth ≤ j) :
    B.panel.walls.length ≤ B.outer.walls.length + Fintype.card κ * walls j := by
  simp only [panel, List.length_append, widen, List.length_map, every_length]
  refine Nat.add_le_add_left ?_ _
  calc
    _ ≤ ∑ _ : κ, walls j :=
      Finset.sum_le_sum fun k _ => (B.req k).block_length _ _ (h k)
    _ = _ := by simp

theorem panel_small {C : ℤ} (hc : 3 ≤ C) (hw : small B.outer.walls C)
    (h : ∀ k, (B.req k).src.mass + 2 ≤ C ∧ (B.req k).dst.mass + 2 ≤ C) :
    small B.panel.walls C := by
  simp only [panel, small_append, small_widen, small_every]
  exact ⟨hw, fun k => (B.req k).block_small _ _ hc (h k).1 (h k).2⟩

theorem panel_mass {j : ℕ} (h : ∀ k, (B.req k).depth ≤ j) :
    B.panel.cost.mass ≤ B.outer.cost.mass + Fintype.card κ * (2 * limit j) := by
  simp only [panel, Text.mass_add, reindex, Text.mass_rename, Text.mass_total]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _ : κ, 2 * limit j :=
      Finset.sum_le_sum fun k _ => (B.req k).block_mass _ _ (h k)
    _ = _ := by simp

end Bundle

end CubicMin.Hard
