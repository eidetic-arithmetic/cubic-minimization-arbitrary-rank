import CubicSquareMinimum

/-! Explicit geometric promises and end-to-end optimizer statements at recession ranks four and five. -/
namespace CubicConeRanks
open CubicPolyhedra CubicOrthantReduction CubicRecursiveCones IntegerLineOptimizer IntegerMonoidCover
open CubicPolyhedralSingularCone CubicSecondOrder OneRecessionDirection TernarySlices RationalProjection
def ConeClass : (k : ℕ) → Objective k → Prop
  | 0,_ => True
  | n+1,f => n+1≤3 ∨ (copositive f ∧ rationalCones f)
private theorem small_cone (k : ℕ) (f : Objective k) (h : k≤3) : ConeClass k f := by
  cases k with | zero => trivial | succ j => exact Or.inl h
theorem four {k : ℕ} (f : Objective k) (dim : k≤4) (h : ConeClass k f) : Family 1 k f := by
  cases k with
  | zero => trivial
  | succ k =>
    rcases h with small|⟨hc,hr⟩
    · exact Or.inl small
    · refine Or.inr ⟨hc,hr,?_⟩; intro v A ha c hm
      have hs := CubicFiberReduction.faces_drop v A ha
      have hr := ((cover_correct A).1 c hm).2.2.2
      change c.rays.length≤3; omega
def rankFour {n : ℕ} (f : Objective n) (A : HPoly n) (dim : rank A≤4)
    (h : ∀ c∈cover A,ConeClass c.rays.length (pullback c f)) :=
  solve 1 f A (fun c hc => four _ (((cover_correct A).1 c hc).2.2.2.trans dim) (h c hc))
theorem rank_four {n : ℕ} (f : Objective n) (A : HPoly n) (dim : rank A≤4) (h) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (rankFour f A dim h) := solve_correct ..

def FiveClass : (k : ℕ) → Objective k → Prop
  | 0,_ => True
  | n+1,f => n+1≤3 ∨ (copositive f ∧ rationalCones f ∧
      (n+1=5 → ∀ v A,A∈faces v → ∀ c∈cover A,ConeClass c.rays.length (pullback c f)))
theorem five {k : ℕ} (f : Objective k) (dim : k≤5) (h : FiveClass k f) : Family 2 k f := by
  cases k with
  | zero => trivial
  | succ k =>
    rcases h with small|⟨hc,hr,sub⟩
    · exact Or.inl small
    · refine Or.inr ⟨hc,hr,?_⟩; intro v A ha c hm
      have hs := CubicFiberReduction.faces_drop v A ha
      have hr := ((cover_correct A).1 c hm).2.2.2
      apply four _ (by omega)
      by_cases he : k+1=5
      · exact sub he _ _ ha _ hm
      · have hb : c.rays.length≤3 := by omega
        exact small_cone _ _ hb
def rankFive {n : ℕ} (f : Objective n) (A : HPoly n) (dim : rank A≤5)
    (h : ∀ c∈cover A,FiveClass c.rays.length (pullback c f)) :=
  solve 2 f A (fun c hc => five _ (((cover_correct A).1 c hc).2.2.2.trans dim) (h c hc))
theorem rank_five {n : ℕ} (f : Objective n) (A : HPoly n) (dim : rank A≤5) (h) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (rankFive f A dim h) := solve_correct ..
end CubicConeRanks

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let claims := [`CubicConeRanks.four, `CubicConeRanks.rank_four, `CubicConeRanks.five, `CubicConeRanks.rank_five]
  for k in claims do
    unless env.contains k do throwError "missing declaration {k}"
  let (_, result) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in result.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
