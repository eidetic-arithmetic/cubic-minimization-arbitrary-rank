import CubicProgram

/-! Recursively enumerable certificates on pairs, and functions computing exact witnesses. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

def Decides (P : ℕ → ℕ → Prop) :=
  ComputablePred (fun x : ℕ × ℕ => P x.1 x.2)

variable {P : ℕ → ℕ → Prop}

theorem pullPred {α β : Type} [Primcodable α] [Primcodable β] {f : α → β}
    {Q : β → Prop} (h : ComputablePred Q) (hf : Computable f) :
    ComputablePred (fun x => Q (f x)) :=
  (h.decide.comp hf).computablePred

theorem Says.pairs (h : Says D Context.closed
    (fun z : ℕ => P z.unpair.1 z.unpair.2)) : Decides P := by
  refine (pullPred h.closed Primrec₂.natPair.to_comp).of_eq ?_
  intro x
  simp

theorem Decides.exists_re (h : Decides P) : REPred (fun x => ∃ n, P x n) := by
  let test (x n : ℕ) := decide (P x n)
  have ht : Computable₂ test := ComputablePred.decide h
  have hc : Partrec₂ (fun x n => Part.some (test x n)) := ht.partrec₂
  refine (Partrec.rfind hc).dom_re.of_eq ?_
  intro x
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,of_decide_eq_true (Nat.rfind_spec hn).choose_spec⟩
  rintro ⟨n,hn⟩
  obtain ⟨i,hi,_⟩ := Nat.rfind_min' (p := test x) (m := n) (decide_eq_true hn)
  exact ⟨i,hi⟩

theorem Decides.witness (h : Decides P) (he : ∀ x, ∃ n, P x n) :
    ∃ f, Computable f ∧ ∀ x, P x (f x) :=
  ⟨_,Computable.find h he,fun x => Nat.find_spec (he x)⟩

theorem race {Q : ℕ → Prop} {R : ℕ → ℕ → Prop} (yes : Decides P) (no : Decides R)
    (hy : ∀ x, Q x ↔ ∃ n, P x n) (hn : ∀ x, ¬Q x ↔ ∃ n, R x n) :
    ComputablePred Q :=
  ComputablePred.computable_iff_re_compl_re'.mpr
    ⟨yes.exists_re.of_eq fun x => (hy x).symm,no.exists_re.of_eq fun x => (hn x).symm⟩

def Program.read {z : A → ℕ} (h : Knows A z) : Program A :=
  ⟨_,_,h.first,h.second⟩

def program : Program Context.closed := Program.read (Reads.input Context.closed.data).first

theorem Program.isPoint (q : Program A) {t : A → ℕ} (ht : Knows A t) :
    Says D A (fun p => (q.input p).feasible (point (q.n p) (t p))) :=
  (q.admissible (Vector.point q.hn ht)).congr fun p => (q.input p).admissible_int _

theorem Program.atPoint {t : A → ℕ} (q : Program A) (ht : Knows A t) :
    Expr D A (fun p => ((q.input p).numerator (point (q.n p) (t p)) : ℝ*)) :=
  (q.eval (Vector.point q.hn ht)).congr fun p => (q.input p).eval_int _

#print axioms Decides.exists_re
#print axioms Decides.witness
end CubicMin.Machine
