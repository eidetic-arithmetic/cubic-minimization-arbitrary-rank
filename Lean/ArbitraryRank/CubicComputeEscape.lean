import CubicEnumeration
import CubicStageProgram

/-! A Turing decision theorem in variable dimension, relative only to the real-closed-field implementation. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

def unbounded (z : ℕ) : Prop := (unpack z).2.escapes
def bounded (z : ℕ) : Prop := (unpack z).2.bounded

theorem no_drop_computable (D : Dialect) :
    Decides (fun z b => (unpack z).2.SafeTest b) :=
  Says.pairs (program.safe (D := D) (Reads.input Context.closed.data).second)

theorem has_lower_computable (D : Dialect) :
    Decides (fun z b => (unpack z).2.LowerTest b) :=
  Says.pairs (program.lower (D := D) (Reads.input Context.closed.data).second)

/-- No arithmetic effectiveness assumption, apart from ordinary real quantifier elimination.
The same program handles all dimensions, wall counts, coefficients and denominators. -/
theorem unbounded_computable (D : Dialect) : ComputablePred unbounded :=
  race (P := fun z b => ¬(unpack z).2.SafeTest b) (R := fun z b => (unpack z).2.LowerTest b)
    (ComputablePred.not (no_drop_computable D)) (has_lower_computable D)
    (fun _ => Input.finite_escape) (fun z => by
      rw [unbounded,Input.escapes_iff,not_not,Input.linear_lower])

theorem bounded_computable (D : Dialect) : ComputablePred bounded :=
  (unbounded_computable D).not.of_eq fun _ => by rw [unbounded,bounded,Input.escapes_iff,not_not]

theorem unbounded_spec (D : Dialect) :
    ∃ f : ℕ → Bool, Computable f ∧ ∀ {n : ℕ} (p : Input n),
      f (packInput p) = true ↔ p.escapes := by
  obtain ⟨f,hf,he⟩ := ComputablePred.computable_iff.mp (unbounded_computable D)
  refine ⟨f,hf,?_⟩
  intro n p
  have h := (congrFun he (packInput p)).symm
  unfold unbounded at h
  rw [unpack_pack] at h
  exact iff_of_eq h

#print axioms unbounded_computable
#print axioms unbounded_spec
end CubicMin.Machine
