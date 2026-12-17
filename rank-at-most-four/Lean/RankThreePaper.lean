import RankThreeMinimum

/-! Statements used in *Computing Cubic Integer Minima on Polyhedra of Recession Rank at Most Three*. -/
namespace RankThreePaper
open CubicPolyhedra IntegerLineOptimizer RationalProjection

/-- The answer specification, expanded to display the original integer witnesses. -/
theorem exactMinimum {n : ℕ} (f : Objective n) (A : List (Inequality n))
    (hr : OneRecessionDirection.rank A ≤ 3) :
    match RankThreeMinimum.solve f A with
    | .empty => ∀ x : Point n, ¬inPoly A (rational x)
    | .unbounded => ∀ B : ℚ, ∃ x : Point n, inPoly A (rational x) ∧ evaluate f x < B
    | .minimum x => inPoly A (rational x) ∧
        ∀ y : Point n, inPoly A (rational y) → evaluate f x ≤ evaluate f y := by
  have h := RankThreeMinimum.solve_correct f A hr
  cases he : RankThreeMinimum.solve f A <;> simpa only [he, Correct] using h

theorem strictPositivity {n : ℕ} (f : Objective n) (A : List (Inequality n))
    (hr : OneRecessionDirection.rank A ≤ 3) :
    RankThreeMinimum.strictlyPositive f A = true ↔
      ∀ x : Point n, inPoly A (rational x) → 0 < evaluate f x :=
  RankThreeMinimum.strictlyPositive_correct f A hr

/-- A caller can run the checked entry point on the two data arguments alone. -/
theorem checkedAnswer {n : ℕ} (f : Objective n) (A : List (Inequality n))
    (hr : OneRecessionDirection.rank A ≤ 3) :
    ∃ a, RankThreeMinimum.checkedSolve f A = some a ∧
      Correct (evaluate f) (fun x => inPoly A (rational x)) a :=
  ⟨_, RankThreeMinimum.checkedSolve_complete f A hr, RankThreeMinimum.solve_correct f A hr⟩

/-- The polynomial used to illustrate the one-parameter sign test. -/
def exampleForm : Objective 3 :=
  [(1, .cubic 0 0 0), (-1, .cubic 0 0 1), (-1, .cubic 0 1 1),
   (1, .cubic 1 1 1), (-1, .cubic 0 1 2)]

theorem exampleValue (x : Point 3) :
    evaluate exampleForm x =
      ((x 0 : ℚ) + x 1) * ((x 0 : ℚ) - x 1)^2 - (x 0 : ℚ) * x 1 * x 2 := by
  simp [evaluate, exampleForm, Monomial.eval]
  ring

theorem exampleDiagonal (t : ℤ) :
    evaluate exampleForm (fun _ => t) = -(t : ℚ)^3 := by
  rw [exampleValue]
  ring

end RankThreePaper
