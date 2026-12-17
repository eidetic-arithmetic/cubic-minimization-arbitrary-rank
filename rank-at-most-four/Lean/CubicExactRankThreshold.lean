import CubicTailComplexity

namespace CubicExactRankThreshold
open CubicThresholdReduction CubicMonotoneTails CubicTailComplexity CubicRawBitInput CubicBitThreshold
open CubicPolyhedra CubicOrthantReduction RationalProjection OneRecessionDirection
variable {p : ℕ}
theorem exact_rank (p r U : ℕ) : rank (orig p r U [])=r := by
  have eq : realRecession (orig p r U [])=realRecession (domain p r) := by
    ext x
    simp only [realRecession,Set.mem_setOf_eq,orig,List.append_nil,box,domain,List.forall_mem_append,List.forall_mem_map]
  rw [rank,eq]; exact rank_exact p r
private theorem penalty_fields (r : ℕ) (c : Clause p) :
    ∀ t∈penalty r c,baseOnly (p:=p) t.2 ∧ fits 2 t.1 := by
  obtain ⟨⟨i,b⟩,⟨j,d⟩,⟨k,e⟩⟩ := c
  cases b <;> cases d <;> cases e <;>
    simp [penalty,expand3,factorsOf,term,baseOnly,List.forall_mem_cons,fits]
theorem fields (r : ℕ) (cs : List (Clause p)) :
    positiveTail (p:=p) (objective r cs) ∧ ∀ t∈objective r cs,fits 2 t.1 := by
  have both (t : ℚ × Monomial (p+r)) (h : t∈objective r cs) : (baseOnly (p:=p) t.2 ∨ 0≤t.1) ∧ fits 2 t.1 := by
    rcases List.mem_append.mp h with a|b
    · obtain ⟨c,mem,hc⟩ := List.mem_flatMap.mp a
      exact ⟨Or.inl (penalty_fields r c t hc).1,(penalty_fields r c t hc).2⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
      exact ⟨Or.inr (show (0:ℚ)≤1 by decide),show fits 2 1 by unfold fits; decide⟩
  exact ⟨fun t ht => (both t ht).1,fun t ht => (both t ht).2⟩
def decision (r : ℕ) (cs : List (Clause p)) :=
  CubicTailComplexity.threshold (p:=p) (objective r cs) [] 1 2 0
theorem reduction (r : ℕ) (cs : List (Clause p)) :
    ((decision r cs).1=true ↔ ∃ a : Fin p → Bool,∀ c∈cs,trueClause a c=true) ∧
    (decision r cs).2≤2^p*(localBudget (max (8*cs.length+r+1) (p+r+1)) 2+1) := by
  have ⟨hf,fw⟩ := fields r cs
  have ⟨eq,cost⟩ := threshold_cost (objective r cs) [] 1 2 0 hf (by simp [positiveRows])
    fw (by simp) (by unfold fits; decide) (by decide)
  have region : orig p r 1 []=domain p r := by simp [orig,box,domain]
  rw [region] at eq
  refine ⟨eq.trans (threshold_zero r cs),?_⟩
  have m := max_le_max_right (p+r+1) (Nat.succ_le_succ (sparse_size r cs))
  have b := mono _ _ 2 m
  exact (show (decision r cs).2≤2^p*(localBudget (max ((objective r cs).length+1) (p+r+1)) 2+1) by simpa [decision] using cost).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right b _))
end CubicExactRankThreshold

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicExactRankThreshold.exact_rank,
    `CubicExactRankThreshold.fields,
    `CubicExactRankThreshold.reduction]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
