import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardPanel
import Mathlib.Data.Fintype.BigOperators

/-! From finite named panels to the dense array used by the optimizer. -/

set_option autoImplicit false
namespace CubicMin.Hard



variable {n : ℕ} {ι : Type}

def sized (p : Input n) (B : ℤ) : Prop :=
  p.denPred = 0 ∧ (∀ w ∈ p.walls, |w.offset| ≤ B ∧ ∀ i, |w.normal i| ≤ B) ∧
    ∀ i j k, |p.coeff i j k| ≤ B

def toWall (u : Linear (Fin n)) : Wall n :=
  ⟨fun i => u.coeff (some i), u.coeff none⟩

@[simp] theorem slack_toWall (u : Linear (Fin n)) (x : Vec n) :
    (toWall u).slack x = u.read (atOne x) := by
  rw [← Text.read_coeff, Fintype.sum_option]
  simp [Wall.slack, toWall, atOne]

namespace Panel

def emit (P : Panel ι) (e : ι ≃ Fin n) : Input n :=
  ⟨(widen e P.walls).map toWall, fun i j k => (reindex e P.cost).coeff (i,j,k), 0⟩

@[simp] theorem feasible_emit (P : Panel ι) (e : ι ≃ Fin n) (x : Vec n) :
    (P.emit e).feasible x ↔ P.feasible (fun i => x (e i)) := by
  rw [feasible, ← holds_widen]
  simp [Input.feasible, emit, holds]

theorem numerator_emit (P : Panel ι) (e : ι ≃ Fin n) (x : Vec n) :
    (P.emit e).numerator x = P.val (fun i => x (e i)) := by
  rw [val, ← read_reindex, ← Text.read_coeff, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Input.numerator, emit, atCube, mul_assoc]
  rw [show liftPoint x = atOne x by funext i; cases i <;> rfl]

theorem reaches_emit (P : Panel ι) (e : ι ≃ Fin n) (z : ℤ) :
    (P.emit e).reaches z ↔ P.reach z := by
  simp only [Input.reaches, feasible_emit, numerator_emit]
  constructor
  · rintro ⟨x,hx,hz⟩
    exact ⟨_,hx,hz⟩
  · rintro ⟨x,hx,hz⟩
    exact ⟨fun i => x (e.symm i), by simpa, by simpa⟩

@[simp] theorem length_emit (P : Panel ι) (e : ι ≃ Fin n) :
    (P.emit e).walls.length = P.walls.length := by simp [emit, widen]

theorem sized_emit (P : Panel ι) (e : ι ≃ Fin n) (B : ℤ)
    (hw : small P.walls B) (hc : P.cost.mass ≤ B) : sized (P.emit e) B := by
  refine ⟨rfl, ?_, ?_⟩
  · intro w h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    have hb := (small_widen e P.walls B).mpr hw u hu
    exact ⟨(u.coeff_bound _).trans hb, fun i => (u.coeff_bound _).trans hb⟩
  · intro i j k
    exact ((reindex e P.cost).coeff_bound (i,j,k)).trans
      (by simpa only [reindex, Text.mass_rename] using hc)

end Panel

end CubicMin.Hard
