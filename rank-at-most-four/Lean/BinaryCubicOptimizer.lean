import BinaryBoundaryMinimum
import BinaryPureCube

/-! Exhaustive binary cubic minimization. The coefficient tests, lattice point
transport and subroutines use the same sparse rational input as Lemma 2.1. -/
namespace BinaryCubicOptimizer
open IntegerLineOptimizer CubicPolyhedra BinaryCriticalRays BinaryCubicEncoding
open BinaryDegenerateMinimum

local instance (p : Coefficients) : Decidable (BinaryPureCube.Pure p) := by
  unfold BinaryPureCube.Pure; infer_instance

def solve (f : Objective 2) : Answer (ℕ × ℕ) :=
  if BinaryPureCube.Pure (collect f) then BinaryPureCube.solve f
  else if BinaryCubicDecision.copositive (collect f).leading then
    match BinaryDoubleFactor.checkedSolve f with
    | some a => a
    | none =>
      match BinaryCoerciveMinimum.solve (collect f) with
      | some z => .minimum z
      | none => BinaryBoundaryMinimum.solve f
  else .unbounded

/-- Exact minimum or unboundedness for every rational cubic on the quadrant. -/
theorem solve_correct
    (f : Objective 2) :
    Correct (fun z => evaluate f (point z)) (fun _ => True) (solve f) := by
  unfold solve
  split
  · exact BinaryPureCube.solve_correct f ‹_›
  · rename_i hf
    split
    · rename_i hp
      have hcop := (BinaryCubicDecision.copositive_correct _).1 hp
      cases h : BinaryDoubleFactor.checkedSolve f with
      | some a => exact BinaryDoubleFactor.checkedSolve_sound f h
      | none =>
        have hi : ¬ BinaryDoubleFactor.InteriorZero (collect f).leading := by
          intro hz
          have hn : Nonzero (collect f).leading := by
            by_cases hb : (collect f).leading.b=0
            · by_cases hc : (collect f).leading.c=0
              · by_cases ha : (collect f).leading.a=0
                · exact (hf ⟨hb,hc,Or.inl ha⟩).elim
                · exact Or.inl ha
              · exact Or.inr (Or.inr (Or.inl hc))
            · exact Or.inr (Or.inl hb)
          obtain ⟨a,hs,_⟩ := BinaryDoubleFactor.checkedSolve_complete f hn hcop hz
          rw [h] at hs; contradiction
        have hstrict := BinaryCoerciveMinimum.solve_spec (collect f)
        cases he : BinaryCoerciveMinimum.solve (collect f) with
        | none =>
          exact BinaryBoundaryMinimum.solve_correct f hcop hi hf
        | some z =>
          rw [he] at hstrict
          refine ⟨trivial,fun y _ => ?_⟩
          simpa only [collect_eval] using hstrict y
    · rename_i hp
      have hh := BinaryCoerciveMinimum.negative_unbounded (collect f) (Bool.eq_false_iff.mpr hp)
      intro b
      obtain ⟨z,hz⟩ := hh b
      exact ⟨z,trivial,by simpa only [collect_eval] using hz⟩

end BinaryCubicOptimizer
