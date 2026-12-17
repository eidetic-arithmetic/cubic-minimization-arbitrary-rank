import CubicFourFiveCones
import CubicBoundedRadical

namespace CubicFourCharts
open CubicPolyhedra CubicOrthantReduction IntegerMonoidCover CubicRecursiveCones
open CubicConeRanks IntegerLineOptimizer TernarySlices RationalProjection OneRecessionDirection

attribute [local irreducible] CubicBoundedRadical.four tower RankThreeMinimum.localSolve

def Allowed (k : ℕ) (f : Objective k) := if e : k=4 then CubicBoundedRadical.four (e ▸ f)=none → ConeClass k f else k≤3
def atFour (f : Objective 4) (p : CubicBoundedRadical.four f=none → ConeClass 4 f) : Answer (Fin 4 → ℕ) :=
  match e : CubicBoundedRadical.four f with
  | some a => transport TernaryQuadratic.toNatPoint a
  | none => tower 1 4 f (four f (by decide) (p e))
theorem at_four (f : Objective 4) (p) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (atFour f p) := by
  unfold atFour; split
  · rename_i a e
    apply TernaryQuadratic.toNat_correct
    have h := CubicBoundedRadical.four_correct f; rw [e] at h; exact h
  · exact tower_correct 1 4 f _
def localRun (k : ℕ) (f : Objective k) (p : Allowed k f) : Answer (Fin k → ℕ) := by
  by_cases e : k=4
  · subst k; exact atFour f (by simpa only [Allowed,dif_pos rfl] using p)
  · exact RankThreeMinimum.localSolve k f
theorem local_correct (k : ℕ) (f : Objective k) (p : Allowed k f) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (localRun k f p) := by
  by_cases e : k=4
  · subst k; simp only [localRun,dif_pos rfl]; exact at_four f (by simpa only [Allowed,dif_pos rfl] using p)
  · simp only [localRun,dif_neg e]; exact RankThreeMinimum.local_correct _ _ (by simpa only [Allowed,dif_neg e] using p)

def collect (P : (k : ℕ) → Objective k → Prop) (run : (k : ℕ) → (f : Objective k) → P k f → Answer (Fin k → ℕ)) {n : ℕ} (f : Objective n) : (cs : List (Cell n)) →
    (∀ c∈cs,P c.rays.length (pullback c f)) → Answer (Point n)
  | [],_ => .empty
  | c::cs,h => merge (evaluate f)
      (transport (param c.anchor c.rays) (run _ _ (h c List.mem_cons_self)))
      (collect P run f cs (fun d hd => h d (List.mem_cons_of_mem _ hd)))
theorem collect_correct (P : (k : ℕ) → Objective k → Prop) (run : (k : ℕ) → (f : Objective k) → P k f → Answer (Fin k → ℕ))
    (run_correct : ∀ k f (p : P k f),Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (run k f p)) {n : ℕ} (f : Objective n) (cs : List (Cell n)) (h) :
    Correct (evaluate f) (fun x => ∃ c∈cs,c.contains x) (collect P run f cs h) := by
  induction cs with
  | nil => simp [collect,Correct]
  | cons c cs ih =>
    let hc := h c List.mem_cons_self
    have loc : Correct (evaluate f) (fun x => c.contains x)
        (transport (param c.anchor c.rays) (run _ (pullback c f) hc)) := by
      apply transport_correct (D:=fun _ => True)
      · simpa only [pullback_eval] using run_correct _ _ hc
      · intro x; simp [Cell.contains]
    convert merge_correct loc (ih _) using 2
    simp [List.mem_cons,or_and_right,exists_or]
def solve {n : ℕ} (f : Objective n) (A : HPoly n) (h : ∀ c∈cover A,Allowed c.rays.length (pullback c f)) :=
  collect Allowed localRun f (cover A) h
theorem original {n : ℕ} (f : Objective n) (A : HPoly n) (h) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve f A h) := by
  simpa only [solve,(cover_correct A).2] using collect_correct _ _ local_correct f _ h
end CubicFourCharts

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicFourCharts.at_four,
    `CubicFourCharts.local_correct,
    `CubicFourCharts.collect_correct,
    `CubicFourCharts.original]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
