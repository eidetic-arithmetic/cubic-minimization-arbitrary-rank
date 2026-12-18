import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardCell
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardEmit

/-! Two nonnegative scales realize a signed affine scaling equation. -/

set_option autoImplicit false
namespace CubicMin.Hard



open Sphere

structure Request (ι : Type) where
  depth : ℕ
  src : Linear ι
  dst : Linear ι

namespace Request

variable {ι κ : Type} (r : Request ι)

abbrev Aux := Bool × Site r.depth

def exactAt (x : ι → ℤ) :=
  r.dst.read (atOne x) = big r.depth * r.src.read (atOne x)

def gap (z : r.Aux → κ) (a : Site r.depth) : Linear κ :=
  lin (z (true,a)) - lin (z (false,a))

noncomputable def block (e : ι → κ) (z : r.Aux → κ) : Panel κ where
  walls :=
    widen (fun i => z (true,i)) (cell r.depth).walls ++
    widen (fun i => z (false,i)) (cell r.depth).walls ++
    eqn (r.src.rename (Option.map e)) (r.gap z (grid r.depth r.depth none)) ++
    eqn (r.dst.rename (Option.map e)) (r.gap z none)
  cost :=
    reindex (fun i => z (true,i)) (cell r.depth).cost +
    reindex (fun i => z (false,i)) (cell r.depth).cost

def valid (x : ι → ℤ) (y : r.Aux → ℤ) : Prop :=
  ((cell r.depth).feasible (fun i => y (true,i)) ∧
    (cell r.depth).feasible (fun i => y (false,i))) ∧
  r.src.read (atOne x) = y (true,grid r.depth r.depth none) - y (false,grid r.depth r.depth none) ∧
  r.dst.read (atOne x) = y (true,none) - y (false,none)

noncomputable def penalty (y : r.Aux → ℤ) :=
  (cell r.depth).val (fun i => y (true,i)) + (cell r.depth).val (fun i => y (false,i))

theorem feasible_block (e : ι → κ) (z : r.Aux → κ) (x : κ → ℤ) :
    (r.block e z).feasible x ↔ r.valid (fun i => x (e i)) (fun i => x (z i)) := by
  simp only [Panel.feasible, block, holds_append, holds_widen, holds_eqn, Text.read_rename,
    atOne_map, gap, Text.read_sub, read_lin, valid, and_assoc]

theorem val_block (e : ι → κ) (z : r.Aux → κ) (x : κ → ℤ) :
    (r.block e z).val x = r.penalty (fun i => x (z i)) := by
  simp only [Panel.val, block, Text.read_add, read_reindex, penalty]

theorem nonneg {x : ι → ℤ} {y : r.Aux → ℤ} (h : r.valid x y) : 0 ≤ r.penalty y :=
  add_nonneg (cell_pos h.1.1) (cell_pos h.1.2)

theorem sound {x : ι → ℤ} {y : r.Aux → ℤ} (h : r.valid x y)
    (he : r.penalty y = 0) : r.exactAt x := by
  have hu := cell_pos h.1.1
  have hv := cell_pos h.1.2
  unfold penalty at he
  have a := cell_sound h.1.1 (by omega)
  have b := cell_sound h.1.2 (by omega)
  rw [exactAt, h.2.2, h.2.1, mul_sub, a, b]

theorem complete {x : ι → ℤ} (h : r.exactAt x) :
    ∃ y, r.valid x y ∧ r.penalty y = 0 := by
  let w := r.src.read (atOne x)
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := cell_complete r.depth (le_max_right w 0)
  obtain ⟨v,hv,h₄,h₅,h₆⟩ := cell_complete r.depth (le_max_right (-w) 0)
  let y : r.Aux → ℤ := fun k => if k.1 then u k.2 else v k.2
  refine ⟨y, ⟨⟨hu, hv⟩, ?_, ?_⟩, (add_eq_zero_iff_of_nonneg
    (cell_pos hu) (cell_pos hv)).mpr ⟨h₁,h₄⟩⟩
  · change w = u _ - v _
    rw [h₂, h₅]
    omega
  · change _ = u none - v none
    rw [h, h₃, h₆, ← mul_sub]
    congr 1
    change w = _
    omega

end Request

end CubicMin.Hard
