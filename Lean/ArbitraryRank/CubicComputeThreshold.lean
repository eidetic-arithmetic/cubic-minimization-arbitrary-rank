import CubicScreenProgram
import CubicComputeEscape
import CubicEffectiveSieve

/-! Both searches for the threshold predicate are Turing computable. The negative search pairs independent lower and sieve witnesses. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

open Powers
variable (U : Refutations D) (F : Frames.Effective D)

theorem Program.survives (q : Program A) {b : A → ℕ} {z : A → ℤ} (hb : Knows A b)
    (hz : Expr D A (fun p => (z p : ℝ*))) :
    Says D A (fun p => U.Survives F (q.input p) (z p) (b p)) := by
  unfold Refutations.Survives
  refine Says.exV q.spatial ?_
  intro B j x hx _
  refine (((q.pull j).stage (z := fun p => z (j p)) (j.known hb) (hz.pull j) hx)).both ?_
  refine Says.slices (j.known q.hn) (j.known hb) ?_
  intro C r _ hk s hs
  refine Says.allV (Shape.fin hk) ?_
  intro E t _ hy _
  refine (((hs.pull t).atPoint hy).eq ((hx.pull r).pull t)).imp ?_
  have hm := (q.pull ((j.thenDo r).thenDo t)).marked (hk := t.known hk) (hs.pull t)
  exact hm.screens U F (t.known (r.known (j.known hb))) (Vector.aff (hn := t.known hk) hy)

def query (z : ℕ) : Prop := (unpack z.unpair.1).2.reaches (integer z.unpair.2)

def yesAt (z t : ℕ) : Prop :=
  let q := unpack z.unpair.1
  let x := point q.1 t
  q.2.feasible x ∧ q.2.numerator x ≤ integer z.unpair.2

def noAt (z t : ℕ) : Prop :=
  let q := (unpack z.unpair.1).2
  q.LowerTest t.unpair.1 ∧ ¬U.Survives F q (integer z.unpair.2) t.unpair.2

theorem query_yes (z) : query z ↔ ∃ t, yesAt z t := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨pointCode x,by unfold yesAt;dsimp only;rw [point_code];exact hx⟩
  exact fun ⟨t,ht⟩ => ⟨_,ht⟩

theorem query_no (z) : ¬query z ↔ ∃ t, noAt U F z t := by
  let q := (unpack z.unpair.1).2
  let a := integer z.unpair.2
  change ¬ q.reaches a ↔ _
  constructor
  · intro h
    have hb : q.bounded := ⟨a,fun x hx => le_of_not_ge fun hh => h ⟨x,hx,hh⟩⟩
    obtain ⟨r,hr⟩ := Input.linear_lower.mp hb
    obtain ⟨b,hb⟩ := not_forall.mp (mt (U.sieve F hb a).mpr h)
    exact ⟨Nat.pair r b,by simp only [noAt,Nat.unpair_pair];exact ⟨hr,hb⟩⟩
  rintro ⟨t,hl,ht⟩ h
  exact ht (U.survives F hl.bounded h _)

theorem yesAt_decides (D : Dialect) : Decides yesAt := by
  have h := Reads.input Context.closed.data
  let q := Program.read (A := Context.closed) h.first.first
  refine Says.pairs (D := D) ?_
  exact (q.isPoint h.second).both (((q.atPoint h.second).le (Expr.signed h.first.second)).congr
    fun _ => Int.cast_le)

theorem noAt_decides : Decides (noAt U F) := by
  have h := Reads.input Context.closed.data
  let q := Program.read (A := Context.closed) h.first.first
  refine Says.pairs (D := D) ?_
  exact (q.lower h.second.first).both
    (q.survives U F (z := fun t => integer (Context.closed.data t).unpair.1.unpair.2)
      h.second.second (Expr.signed h.first.second)).no

include U F in
theorem threshold_computable : ComputablePred query :=
  race (yesAt_decides D) (noAt_decides U F) query_yes (query_no U F)

def packQuery {n : ℕ} (p : Input n) (a : ℤ) : ℕ := Nat.pair (packInput p) (signedCode a)

@[simp] theorem query_pack {n : ℕ} (p : Input n) (a : ℤ) :
    query (packQuery p a) ↔ p.reaches a := by
  rw [query,packQuery,Nat.unpair_pair,integer_signedCode,unpack_pack]

include U F in
theorem threshold_spec :
    ∃ f : ℕ → Bool, Computable f ∧ ∀ {n : ℕ} (p : Input n) (a : ℤ),
      f (packQuery p a) = true ↔ p.reaches a := by
  obtain ⟨f,hf,he⟩ := ComputablePred.computable_iff.mp (threshold_computable U F)
  refine ⟨f,hf,?_⟩
  intro n p a
  exact (iff_of_eq (congrFun he _).symm).trans (query_pack p a)

#print axioms Program.survives
#print axioms threshold_computable
#print axioms threshold_spec
end CubicMin.Machine
