import CubicQBind

/-! Computable evaluation at the zero assignment. Only constant monomials survive, so all sign checks reduce to comparisons of counts. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical

variable {A B C : Zone}

variable {α β : Type} [Primcodable β] [Inhabited β] {c : α → ℕ}

def count (l : List β) (b : β → Bool) :=
  (l.flatMap (fun i => bif b i then [(0:ℕ)] else [])).length

theorem c_count {l : α → List β} {b : β → Bool} (hl : Reads c l)
    (h : ∀ {σ : Type} {d : σ → ℕ} {v : σ → β}, Reads d v → Reads d (fun p => b (v p))) :
    Reads c (fun p => count (l p) b) := by
  unfold count
  refine Reads.length (hl.flat ?_)
  intro σ d j hj a ha
  exact (h ha).ite (Reads.const _) (Reads.const _)

omit [Primcodable β] [Inhabited β] in
theorem count_pos (l : List β) (b : β → Bool) : 0 < count l b ↔ ∃ i ∈ l, b i = true := by
  induction l with
  | nil => simp [count]
  | cons i l ih =>
    unfold count at *
    cases hb : b i
    · simp only [List.flatMap_cons,hb,Bool.cond_false,List.nil_append,ih]
      simp [hb]
    · simp [hb]

def mass (v : Block) := count v fun i => i.length == 0
theorem mass_eval (v : Block) : evalB 0 v = (mass v : ℝ) := by
  induction v with
  | nil => simp [evalB,mass,count]
  | cons i l ih =>
    unfold evalB mass count at *
    cases i <;> simp [ih,add_comm]

theorem c_mass {v : α → Block} (h : Reads c v) : Reads c (fun p => mass (v p)) :=
  c_count h fun hi => hi.length.testEq (Reads.const _)

def atomTest (a : Atom) :=
  bif a.1 then decide (mass a.2.2 + 1 ≤ mass a.2.1) else mass a.2.1 == mass a.2.2

theorem atomTest_spec (a : Atom) : atomTest a = true ↔ RealQE.accepts a.1 (read 0 a.2) := by
  unfold atomTest RealQE.accepts read
  cases a.1 <;> simp [mass_eval,sub_eq_zero,sub_pos]

theorem c_atomTest {a : α → Atom} (h : Reads c a) :
    Reads c (fun p => atomTest (a p)) :=
  h.fst.ite ((c_mass h.snd.snd).succ.testLe (c_mass h.snd.fst))
    ((c_mass h.snd.fst).testEq (c_mass h.snd.snd))

def pieceTest (a : Piece) := count (positive a) (fun x => !(atomTest x)) == 0

theorem pieceTest_spec (a : Piece) : pieceTest a = true ↔ pass 0 (positive a) := by
  rw [pieceTest,beq_iff_eq,show count (positive a) (fun x => !(atomTest x)) = 0 ↔ ¬0 < count (positive a) (fun x => !(atomTest x)) by omega, count_pos]
  simp [pass,← atomTest_spec]

theorem c_pieceTest {a : α → Piece} (h : Reads c a) :
    Reads c (fun p => pieceTest (a p)) := by
  have hp : Reads c (fun p => positive (a p)) :=
    ((Reads.const true).pair h.snd.fst).cons h.fst
  exact (c_count (b := fun x => !(atomTest x)) hp (fun hx =>
    ((c_atomTest hx).ite (Reads.const false) (Reads.const true)).congr fun p => by
      cases atomTest _ <;> rfl)).testEq (Reads.const 0)

def close (l : Code) := decide (1 ≤ count l pieceTest)
theorem close_spec (l : Code) : close l = true ↔ holds 0 l := by
  rw [close,decide_eq_true_iff,show (1 ≤ count l pieceTest) ↔ 0 < count l pieceTest from Iff.rfl,
    count_pos]
  simp only [holds,pieceTest_spec]

theorem c_close {l : α → Code} (h : Reads c l) : Reads c (fun p => close (l p)) :=
  (Reads.const 1).testLe (c_count h c_pieceTest)

#print axioms close_spec
#print axioms c_close
end CubicMin.Machine.QE
