import TernaryCriticalTail
import CubicEmbeddingPresentation

/-! Original H-polyhedron output for a mixture of the verified copositive
ternary cell classes in arbitrary ambient dimension. -/
namespace ThreeRecessionDirections
open CubicPolyhedra CubicOrthantReduction IntegerLineOptimizer TernarySlices
open IntegerMonoidCover TernarySecondOrder TernaryCriticalTail RationalProjection

abbrev Trial := Sum Certificate TernaryNormOptimizer.Trial
def pass (f : Objective 3) : Trial → Prop
  | .inl z => passes f z
  | .inr z => TernaryNormOptimizer.pass f z
instance (f : Objective 3) (z : Trial) : Decidable (pass f z) := by cases z <;> unfold pass <;> infer_instance

def ready (f : Objective 3) := copositive f ∧ ∃ z,pass f z

theorem rational_ready (f : Objective 3) (hc : copositive f) (hr : rationalWitness f) : ready f := by
  obtain ⟨z,hz⟩ := exists_certificate f hc hr
  exact ⟨hc,.inl z,hz⟩

theorem field_ready {K : Type*} [Field K] [NumberField K] (f : Objective 3)
    (P : CubicEmbeddingPresentation.Presentation K f) : ready f := by
  let c := CubicEmbeddingPresentation.origin f P
  obtain ⟨z,hz⟩ := TernaryNormOptimizer.terminates f c
  exact ⟨TernaryNormOptimizer.chart_copositive f c,.inr z,hz⟩

def run (f : Objective 3) (hc : copositive f) : (z : Trial) → pass f z → Answer (Point 3)
  | .inl z,_ => TernaryCriticalTail.run f z
  | .inr z,h => TernaryNormOptimizer.run f hc z h

theorem run_correct (f : Objective 3) (hc : copositive f) (z : Trial) (h : pass f z) :
    Correct (evaluate f) nonneg (run f hc z h) := by
  rcases z with (⟨B,p⟩|v)|t
  · exact tail_correct f hc B p h
  · exact fiber_correct f hc h
  · exact TernaryNormOptimizer.run_correct f hc t h

def LocalReady : (k : ℕ) → Objective k → Prop
  | 3,f => ready f
  | k,_ => k≤2

def localSolve : (k : ℕ) → (f : Objective k) → LocalReady k f → Answer (Fin k → ℕ)
  | 3,f,h => transport TernaryQuadratic.toNatPoint (run f h.1 _ (Encodable.choose_spec h.2))
  | k,f,_ => TernaryQuadratic.binaryRun k f

theorem local_correct (k : ℕ) (f : Objective k) (h : LocalReady k f) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (localSolve k f h) := by
  match k with
  | 0 | 1 | 2 => exact TernaryQuadratic.binaryRun_correct _ (by decide) f
  | 3 => exact TernaryQuadratic.toNat_correct _ (run_correct f h.1 _ (Encodable.choose_spec h.2))
  | k+4 => exact False.elim (by change k+4≤2 at h; omega)

def collection {n : ℕ} (f : Objective n) : (cs : List (Cell n)) →
    (∀ c∈cs,LocalReady c.rays.length (pullback c f)) → Answer (Point n)
  | [],_ => .empty
  | c::cs,h => merge (evaluate f)
    (transport (param c.anchor c.rays) (localSolve _ _ (h c List.mem_cons_self)))
    (collection f cs (fun d hd => h d (List.mem_cons_of_mem _ hd)))

theorem collection_correct {n : ℕ} (f : Objective n) (cs : List (Cell n)) (h) :
    Correct (evaluate f) (fun x => ∃ c∈cs,c.contains x) (collection f cs h) := by
  induction cs with
  | nil => simp [collection,Correct]
  | cons c cs ih =>
    let hc := h c List.mem_cons_self
    have hl : Correct (evaluate f) (fun x => c.contains x)
        (transport (param c.anchor c.rays) (localSolve _ _ hc)) := by
      apply transport_correct (D:=fun _ => True)
      · simpa only [pullback_eval] using local_correct _ _ hc
      · intro x; simp [Cell.contains]
    convert merge_correct hl (ih (fun d hd => h d (List.mem_cons_of_mem _ hd))) using 2
    simp [List.mem_cons,or_and_right,exists_or]

def Covers {n : ℕ} (f : Objective n) (A : HPoly n) :=
  ∀ c∈cover A,LocalReady c.rays.length (pullback c f)

def solve {n : ℕ} (f : Objective n) (A : HPoly n) (h : Covers f A) := collection f (cover A) h

theorem solve_correct {n : ℕ} (f : Objective n) (A : HPoly n) (h : Covers f A) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve f A h) := by
  simpa only [solve,← (cover_correct A).2] using collection_correct f (cover A) h

end ThreeRecessionDirections
