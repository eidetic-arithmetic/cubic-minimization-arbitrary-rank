import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardBudget

/-! The complete arithmetic-to-cubic reduction with projection on the original coordinates. -/

set_option autoImplicit false
namespace CubicMin.Hard



namespace Program

variable {A G : Type} [Fintype A] [Fintype G] (P : Program A G)
variable {n : ℕ} (e : P.Vars ≃ Fin n)

/-- The original variables are actual coordinates of the output. -/
def original (a : A) : Fin n := e (.inl (.inl a))

theorem original_injective : Function.Injective (P.original e) := by
  intro a b h
  exact Sum.inl.inj (Sum.inl.inj (e.injective h))

theorem projects {z : Vec n} (hz : (P.output e).feasible z)
    (hc : (P.output e).numerator z ≤ 0) :
    P.solves (fun a => z (P.original e a)) := by
  rw [output, Panel.numerator_emit] at hc
  obtain ⟨h₁,h₂⟩ := P.network.project P.positive ((P.panel.feasible_emit e z).mp hz) hc
  exact P.sound h₁ h₂

/-- Extension preserves the assignment even for disconnected multiplication graphs. -/
theorem lifts {x : A → ℤ} (hx : P.solves x) :
    ∃ z, (P.output e).feasible z ∧ (P.output e).numerator z = 0 ∧
      ∀ a, z (P.original e a) = x a := by
  obtain ⟨z,hz,vz,ez⟩ := P.complete_at hx
  obtain ⟨u,hu,hv,eu⟩ := P.network.extend_at hz
  have hvu : P.panel.val u = 0 := hv.trans vz
  refine ⟨fun i => u (e.symm i), ?_, ?_, ?_⟩
  · simp only [output, Panel.feasible_emit, Equiv.symm_apply_apply]
    exact hu
  · simpa only [output, Panel.numerator_emit, Equiv.symm_apply_apply] using hvu
  · intro a
    simp only [original, Equiv.symm_apply_apply]
    exact (eu _).trans (ez a)

/-- This theorem uses no arithmetic conjecture. Bit complexity of the source language
and of the uniform constructor is discussed in the accompanying paper. -/
theorem reduction {b : ℕ} (hr : small P.rows (2^b)) :
    n ≤ numberOfVars (Fintype.card A) (Fintype.card G) P.depth ∧
    (P.output e).walls.length ≤
      numberOfRows (Fintype.card A) (Fintype.card G) P.rows.length P.depth ∧
    sized (P.output e) (2^outputBits (Fintype.card G) P.depth b) ∧
    Function.Injective (P.original e) ∧
    (∀ x, P.solves x ↔ ∃ z, (P.output e).feasible z ∧ (P.output e).numerator z = 0 ∧
      ∀ a, z (P.original e a) = x a) ∧
    ((P.output e).reaches 0 ↔ P.accepts) ∧
    (∀ z, (P.output e).feasible z → 0 ≤ (P.output e).numerator z) ∧
    (∃ z, (P.output e).best z) ∧
    ∀ z, (P.output e).best z →
      ((P.output e).value z = 0 ∧ P.accepts) ∨
      ((P.output e).value z = 1 ∧ ¬P.accepts) := by
  refine ⟨P.dimension e,P.row_bound e,P.bit_bound e hr,P.original_injective e,?_,
    P.reaches_zero e,fun _ h => P.nonneg e h,P.optimum e,fun _ h => P.gap e h⟩
  intro x
  refine ⟨P.lifts e,?_⟩
  rintro ⟨z,hz,hv,he⟩
  have h := P.projects e hz hv.le
  rwa [funext he] at h

end Program

end CubicMin.Hard
