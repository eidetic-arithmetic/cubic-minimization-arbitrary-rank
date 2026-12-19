import CubicComputeEscape

/-! A total output format for the optimizer. The optimal point and the two integers of its exact rational value are part of the output. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

def rational (a : ℕ) : ℚ := (integer a.unpair.1 : ℚ) / ((a.unpair.2 + 1 : ℕ) : ℚ)

def rationalCode (r : ℚ) := Nat.pair (signedCode r.num) (r.den - 1)

@[simp] theorem rational_code (r) : rational (rationalCode r) = r := by
  simp only [rational,rationalCode,Nat.unpair_pair,integer_signedCode,
    Nat.sub_add_cancel r.den_pos,Rat.num_div_den]

def readVerdict (n y : ℕ) : Verdict n :=
  if y.unpair.1 = 0 then .empty
  else if y.unpair.1 = 1 then .unbounded
  else .optimal (point n y.unpair.2.unpair.1) (rational y.unpair.2.unpair.2)

def blank (z : ℕ) : ℕ :=
  let a := z.unpair
  Nat.pair a.1 (Nat.pair a.2.unpair.1 (Nat.pair 0 a.2.unpair.2.unpair.2))

theorem blank_comp : Computable blank := by
  have h := Reads.input (id : ℕ → ℕ)
  obtain ⟨f,hf,he⟩ := h.first.codePair (h.second.first.codePair
    ((Reads.const 0).codePair h.second.second.second))
  exact hf.of_eq fun z => he z

theorem tensor_zero (n) : tensor n 0 = fun _ _ _ => 0 := by
  have h : fieldList 0 = [] := fieldList_encode []
  funext i j k
  simp [tensor,fieldAt,h,integer]

theorem blank_eq (z) : unpack (blank z) = ⟨(unpack z).1,(unpack z).2.flat⟩ := by
  unfold blank unpack
  dsimp only
  rw [Nat.unpair_pair]
  apply congrArg (Sigma.mk z.unpair.1)
  simp only [parse,Nat.unpair_pair,tensor_zero,Input.flat]

def empty (z : ℕ) := ¬∃ x, (unpack z).2.feasible x

def optimal {n : ℕ} (q : Input n) (t : ℕ) :=
  let x := point n t.unpair.1
  let a := t.unpair.2.unpair.1
  q.feasible x ∧ q.numerator x = integer a ∧ t.unpair.2.unpair.2 = q.denPred ∧
    ¬q.reaches (integer a - 1)

def accepts (z y : ℕ) : Prop :=
  (y.unpair.1 = 0 ∧ empty z) ∨ (y.unpair.1 = 1 ∧ unbounded z) ∨
    (y.unpair.1 = 2 ∧ optimal (unpack z).2 y.unpair.2)

theorem accepts_correct {z y} (h : accepts z y) :
    (unpack z).2.correct (readVerdict (unpack z).1 y) := by
  rcases h with ⟨h₁,h⟩|⟨h₁,h⟩|⟨h₁,hf,he,hd,hl⟩
  · simpa only [readVerdict,h₁,ite_true,Input.correct,empty] using h
  · simp only [readVerdict,h₁,one_ne_zero,ite_false,ite_true,Input.correct]
    exact h
  simp only [readVerdict,h₁,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,
    ite_false,Input.correct,Input.best_iff,rational,Input.value,he,hd]
  exact ⟨⟨hf,hl⟩,trivial⟩

theorem has_output (z : ℕ) : ∃ y, accepts z y := by
  by_cases he : empty z
  · exact ⟨Nat.pair 0 0,Or.inl ⟨by simp,he⟩⟩
  by_cases hu : unbounded z
  · exact ⟨Nat.pair 1 0,Or.inr (Or.inl ⟨by simp,hu⟩)⟩
  let q := (unpack z).2
  have hb : q.bounded := Classical.byContradiction fun h => hu (q.escapes_iff.mpr h)
  obtain ⟨x,hx⟩ := q.attained hb (not_not.mp he)
  obtain ⟨hf,hl⟩ := (q.best_iff x).mp hx
  let a := Nat.pair (signedCode (q.numerator x)) q.denPred
  refine ⟨Nat.pair 2 (Nat.pair (pointCode x) a),Or.inr (Or.inr ⟨by simp,?_⟩)⟩
  simp only [optimal,a,Nat.unpair_pair,point_code,integer_signedCode]
  exact ⟨hf,rfl,rfl,hl⟩

theorem Says.pred {z : A → ℕ} {P : ℕ → Prop} (h : ComputablePred P) (hz : Knows A z) :
    Says D A (fun p => P (z p)) :=
  (Says.read (D := D) (hz.map h.decide)).congr fun _ => decide_eq_true_iff

theorem Says.sameNat {z x : A → ℕ} (h : Knows A z) (g : Knows A x) :
    Says D A (fun p => z p = x p) :=
  (Says.read (D := D) (h.testEq g)).congr fun _ => beq_iff_eq

#print axioms blank_comp
#print axioms accepts_correct
#print axioms has_output
end CubicMin.Machine
