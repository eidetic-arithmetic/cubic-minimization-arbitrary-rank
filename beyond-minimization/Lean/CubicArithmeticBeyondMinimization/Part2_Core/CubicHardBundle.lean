import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardRequest
import Mathlib.Data.Fintype.Sum

/-! Compile a finite family of scaling requests with a nonnegative outer objective. -/

set_option autoImplicit false
namespace CubicMin.Hard



structure Bundle (ι κ : Type) where
  outer : Panel ι
  req : κ → Request ι

namespace Bundle

variable {ι κ : Type} (B : Bundle ι κ)

abbrev Names := ι ⊕ ((k : κ) × (B.req k).Aux)

def aux (k : κ) (i : (B.req k).Aux) : B.Names := Sum.inr ⟨k,i⟩

def ext (x : ι → ℤ) (y : (k : κ) → (B.req k).Aux → ℤ) : B.Names → ℤ
  | .inl i => x i
  | .inr ⟨k,i⟩ => y k i

noncomputable def part (k : κ) : Panel B.Names :=
  (B.req k).block Sum.inl (B.aux k)

def correct (x : ι → ℤ) := B.outer.feasible x ∧ ∀ k, (B.req k).exactAt x
def positive := ∀ x, B.outer.feasible x → 0 ≤ B.outer.val x

variable [Fintype κ]

noncomputable def panel : Panel B.Names where
  walls := widen Sum.inl B.outer.walls ++ every (fun k => (B.part k).walls)
  cost := reindex Sum.inl B.outer.cost + Text.total (fun k => (B.part k).cost)

theorem feasible_iff (z : B.Names → ℤ) : B.panel.feasible z ↔
    B.outer.feasible (fun i => z (.inl i)) ∧
      ∀ k, (B.req k).valid (fun i => z (.inl i)) (fun i => z (B.aux k i)) := by
  rw [Panel.feasible, panel]
  simp only [holds_append, holds_widen, holds_every]
  exact and_congr_right' (forall_congr' fun k => (B.req k).feasible_block _ _ _)

theorem val_eq (z : B.Names → ℤ) : B.panel.val z =
    B.outer.val (fun i => z (.inl i)) +
      ∑ k, (B.req k).penalty (fun i => z (B.aux k i)) := by
  simp only [Panel.val, panel, Text.read_add, read_reindex, Text.read_total]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => (B.req k).val_block _ _ _)

theorem extend_at {x : ι → ℤ} (h : B.correct x) :
    ∃ z, B.panel.feasible z ∧ B.panel.val z = B.outer.val x ∧ ∀ i, z (.inl i) = x i := by
  classical
  choose y hy hz using fun k => (B.req k).complete (h.2 k)
  refine ⟨B.ext x y, (B.feasible_iff _).mpr ⟨h.1,hy⟩, ?_,fun _ => rfl⟩
  rw [B.val_eq]
  change B.outer.val x + (∑ k, (B.req k).penalty (y k)) = _
  rw [Finset.sum_eq_zero (fun k _ => hz k), add_zero]

theorem extend {x : ι → ℤ} (h : B.correct x) :
    ∃ z, B.panel.feasible z ∧ B.panel.val z = B.outer.val x := by
  obtain ⟨z,hz,hv,_⟩ := B.extend_at h
  exact ⟨z,hz,hv⟩

theorem nonneg (hp : B.positive) {z : B.Names → ℤ} (hz : B.panel.feasible z) :
    0 ≤ B.panel.val z := by
  obtain ⟨hx, hy⟩ := (B.feasible_iff z).mp hz
  rw [B.val_eq]
  exact add_nonneg (hp _ hx) (Finset.sum_nonneg fun k _ => (B.req k).nonneg (hy k))

theorem project (hp : B.positive) {z : B.Names → ℤ} (hz : B.panel.feasible z)
    (hc : B.panel.val z ≤ 0) :
    B.correct (fun i => z (.inl i)) ∧ B.outer.val (fun i => z (.inl i)) = 0 := by
  obtain ⟨hx, hy⟩ := (B.feasible_iff z).mp hz
  have hv := hc.antisymm (B.nonneg hp hz)
  rw [B.val_eq] at hv
  have hn := fun k => (B.req k).nonneg (hy k)
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (hp _ hx)
    (Finset.sum_nonneg fun k _ => hn k)).mp hv
  exact ⟨⟨hx, fun k => (B.req k).sound (hy k)
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp h₂ k (Finset.mem_univ k))⟩,h₁⟩

theorem reach_zero (hp : B.positive) :
    B.panel.reach 0 ↔ ∃ x, B.correct x ∧ B.outer.val x = 0 := by
  constructor
  · rintro ⟨z,hz,hc⟩
    exact ⟨_, B.project hp hz hc⟩
  · rintro ⟨x,hx,hc⟩
    obtain ⟨z,hz,hv⟩ := B.extend hx
    exact ⟨z,hz,(hv.trans hc).le⟩

end Bundle

end CubicMin.Hard
