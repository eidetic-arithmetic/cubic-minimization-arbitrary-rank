import CubicComputeThreshold
import CubicMachineOutput

/-! One total computable optimizer on all numerical inputs, relative to explicitly specified arithmetic algorithms. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

open Powers

def predecessor (z : ℕ) : ℕ := Nat.pair z.unpair.1 (z.unpair.2 + 1)

@[simp] theorem integer_predecessor (z : ℕ) :
    integer (predecessor z) = integer z - 1 := by
  simp [integer,predecessor,sub_sub]

theorem empty_decision (hq : ComputablePred query) : ComputablePred empty := by
  have h : Computable (fun z => Nat.pair (blank z) (signedCode 0)) :=
    Primrec₂.natPair.to_comp.comp blank_comp (Computable.const _)
  refine (pullPred hq h).not.of_eq ?_
  intro z
  rw [query,Nat.unpair_pair,integer_signedCode,blank_eq]
  exact not_congr (Input.flat_reaches _)

theorem prev_test {z a : A → ℕ} (hq : ComputablePred query) (hz : Knows A z)
    (ha : Knows A a) : Says D A (fun p => ¬(unpack (z p)).2.reaches (integer (a p) - 1)) := by
  have hc : Knows A (fun p => predecessor (a p)) := ha.first.codePair ha.second.succ
  refine (Says.pred (D := D) hq.not (hz.codePair hc)).congr ?_
  intro p
  rw [query,Nat.unpair_pair,integer_predecessor]

theorem optimal_test {z t : A → ℕ} (hq : ComputablePred query)
    (hz : Knows A z) (ht : Knows A t) :
    Says D A (fun p => optimal (unpack (z p)).2 (t p)) := by
  let q := Program.read hz
  have he : Says D A (fun p => (q.input p).numerator (point (q.n p) (t p).unpair.1) =
      integer (t p).unpair.2.unpair.1) :=
    ((q.atPoint ht.first).eq (Expr.signed ht.second.first)).congr fun _ => Int.cast_inj
  exact (q.isPoint ht.first).both (he.both
    ((Says.sameNat ht.second.second hz.second.second.second).both (prev_test hq hz ht.second.first)))

theorem output_decision (D : Dialect) (hq : ComputablePred query) : Decides accepts := by
  have h := Reads.input Context.closed.data
  refine Says.pairs (D := D) ?_
  exact ((Says.sameNat h.second.first (Reads.const 0)).both
    (Says.pred (empty_decision hq) h.first)).either
    (((Says.sameNat h.second.first (Reads.const 1)).both (Says.pred (unbounded_computable D)
      h.first)).either ((Says.sameNat h.second.first (Reads.const 2)).both
      (optimal_test hq h.first h.second.second)))

theorem optimizer_of_threshold (D : Dialect) (hq : ComputablePred query) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ z,
      (unpack z).2.correct (readVerdict (unpack z).1 (f z)) := by
  obtain ⟨f,hf,h⟩ := (output_decision D hq).witness has_output
  exact ⟨f,hf,fun z => accepts_correct (h z)⟩

theorem optimizer_computable (U : Refutations D) (F : Frames.Effective D) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ z,
      (unpack z).2.correct (readVerdict (unpack z).1 (f z)) :=
  optimizer_of_threshold D (threshold_computable U F)

/-- The output includes an optimizer and an exact rational value when the
minimum is finite. All dimensions share the very same function f. -/
theorem optimizer_spec (U : Refutations D) (F : Frames.Effective D) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ {n : ℕ} (q : Input n),
      q.correct (readVerdict n (f (packInput q))) := by
  obtain ⟨f,hf,h⟩ := optimizer_computable U F
  refine ⟨f,hf,?_⟩
  intro n q
  specialize h (packInput q)
  rw [unpack_pack] at h
  exact h

#print axioms optimizer_of_threshold
#print axioms optimizer_computable
#print axioms optimizer_spec
end CubicMin.Machine
