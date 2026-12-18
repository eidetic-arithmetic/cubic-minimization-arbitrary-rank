import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardSize
import Mathlib.Data.Fintype.Sigma

/-! Finite indexing and extension by a zero-cost point for one nonnegative scaling relation. -/

set_option autoImplicit false
namespace CubicMin.Hard



namespace Sphere

abbrev Site (j : ℕ) := Option ((k : Fin (j+1)) × Slot k.val)

def grid (j : ℕ) : Names (Site j) := fun i k =>
  if h : i ≤ j then some ⟨⟨i, Nat.lt_succ_of_le h⟩,k⟩ else none

noncomputable def cell (j : ℕ) : Panel (Site j) :=
  ⟨fitRows none (grid j) j, allCost none (grid j) j⟩

theorem site_bound (j : ℕ) : Fintype.card (Site j) ≤ (j+1)*(j+2)+1 := by
  simp only [Site, Fintype.card_option, Fintype.card_sigma, Slot, Fintype.card_fin]
  have h : ∑ k : Fin (j+1), (k.val+1+1) ≤ (j+1)*(j+2) := by
    calc
      _ ≤ ∑ _ : Fin (j+1), (j+2) := Finset.sum_le_sum fun k _ => by omega
      _ = _ := by simp
  exact Nat.succ_le_succ h

variable {j : ℕ}

theorem cell_pos {x : Site j → ℤ} (hx : (cell j).feasible x) :
    0 ≤ (cell j).val x := by
  have h := (holds_fitRows _ _ _ _).mp hx
  rw [Panel.val, cell]
  exact (read_allCost x none (grid j) j).symm ▸ cost_nonneg h.2 h.1

theorem cell_sound {x : Site j → ℤ} (hx : (cell j).feasible x)
    (hz : (cell j).val x = 0) : x none = big j * x (grid j j none) := by
  have h := (holds_fitRows _ _ _ _).mp hx
  simp only [Panel.val, cell, read_allCost] at hz
  exact scale_sound h.2 h.1 hz

theorem cost_congr {t : ℤ} {u v : Table} (h : ∀ i ≤ j, u i = v i) :
    cost t u j = cost t v j := by
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [cost, cost, ih (fun k hk => h k (Nat.le_succ_of_le hk)),
      h i (Nat.le_succ i), h (i+1) le_rfl]

theorem cell_complete (j : ℕ) {a : ℤ} (ha : 0 ≤ a) :
    ∃ x : Site j → ℤ, (cell j).feasible x ∧ (cell j).val x = 0 ∧
      x (grid j j none) = a ∧ x none = big j*a := by
  obtain ⟨v, hv, h₁, h₂⟩ := scale_complete (j := j) ha
  let x : Site j → ℤ
    | none => big j * a
    | some ⟨k,r⟩ => v k.val r
  have he (i : ℕ) (hi : i ≤ j) : readTable x (grid j) i = v i := by
    funext k
    simp [readTable, grid, hi, x]
  refine ⟨x, ?_, ?_, ?_, rfl⟩
  · apply (holds_fitRows _ _ _ _).mpr
    refine ⟨mul_nonneg (le_trans (by decide) (big_gt j).le) ha, ?_, ?_⟩
    · rw [he 0 (Nat.zero_le j)]
      exact hv.1
    · intro k hk
      rw [he k hk]
      exact hv.2 _ hk
  · simp only [Panel.val, cell, read_allCost]
    rw [cost_congr he]
    exact h₂
  · exact (congrFun (he j le_rfl) none).trans h₁

end Sphere

end CubicMin.Hard
