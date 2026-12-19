import CubicQReindex

/-! Compile a quantifier over a block whose arity is part of the input. Only a finite prefix of the auxiliary sequence is read. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical

variable {A B C : Zone}

def stack (n : ℕ) (x v : Input) (i : ℕ) := if i < n then x i else v (i-n)

@[simp] theorem stack_zero (x v) : stack 0 x v = v := by funext i;simp [stack]
@[simp] theorem stack_low {i n} (h : i < n) (x v) : stack n x v i = x i := ite_eq_left h
@[simp] theorem stack_high (n i x v) : stack n x v (i+n) = v i := by
  simp [stack,Nat.not_lt.mpr (Nat.le_add_left n i)]

theorem stack_succ (n : ℕ) (x : Input) (v : Input) :
    stack (n+1) x v = stack n x (push (x n) v) := by
  funext i
  rcases lt_trichotomy i n with hl|hl|hl
  · simp [stack,hl,Nat.lt_succ_of_lt hl]
  · simp [hl,stack]
  simp only [stack,push,ite_eq_right (show ¬ i < n + 1 by omega),ite_eq_right hl.not_gt,
    ite_eq_right (show i-n ≠ 0 by omega),Nat.sub_sub]

theorem stack_all (n : ℕ) (v : Input) (P : Input → Prop) :
    (∀ x, P (stack (n+1) x v)) ↔ ∀ a x, P (stack n x (push a v)) := by
  constructor
  · intro h a x
    have he : stack (n+1) (Function.update x n a) v = stack n x (push a v) := by
      rw [stack_succ,Function.update_self]
      funext i
      by_cases hi : i < n
      · simp [stack,hi,Function.update_of_ne hi.ne]
      simp [stack,hi]
    rw [← he]
    exact h _
  intro h x
  rw [stack_succ]
  exact h _ _

def free (A : Zone) : Zone := ⟨A × Input,fun p => A.data p.1,Prod.snd⟩

theorem projectOne {l : A → Code} (hl : Seen A l) :
    Build A fun p (s : Code) => ∀ v, holds v s ↔ ∀ x, holds (push x v) (l p) := by
  have hv : Seen (free A) (fun p => l p.1) :=
    hl.pull (a := fun p : free A => p.1) (Reads.input _)
  have ht : Says (free A) (fun p => ∀ x, holds (push x p.2) (l p.1)) :=
    Says.all (A := free A) (P := fun p x => holds (push x p.2) (l p.1))
      (Coords.holds (A := above (free A)) Coords.current (previous hv))
  obtain ⟨f,hf,he⟩ := ht.program
  exact ⟨_,(Reads.input _).map hf,fun p v => he (p,v)⟩

theorem projectMany {l : A → Code} {n : A → ℕ} (hl : Seen A l) (hn : Seen A n) :
    Build A fun p (s : Code) => ∀ v, holds v s ↔ ∀ x, holds (stack (n p) x v) (l p) := by
  refine Build.iterate (P := fun p i (s : Code) =>
    ∀ v, holds v s ↔ ∀ x, holds (stack i x v) (l p)) hn
      ⟨_,hl,fun p v => by simp⟩ ?_
  intro B j i r _ hr _ he
  obtain ⟨s,hs,es⟩ := projectOne hr
  refine ⟨s,hs,fun p v => ?_⟩
  rw [es,stack_all (i p) v (fun v => holds v (l (j p)))]
  exact forall_congr' fun x => he p (push x v)

def many (n : A → ℕ) : Zone :=
  ⟨A × Input,fun p => A.data p.1,fun p => stack (n p.1) p.2 (A.env p.1)⟩

theorem Says.allTuple {P : A → Input → Prop} {n : A → ℕ} (hn : Seen A n)
    (h : Says (many n) (fun p => P p.1 p.2)) :
    Says A (fun p => ∀ x, P p x) := by
  obtain ⟨f,hf,he⟩ := h.program
  obtain ⟨s,hs,es⟩ := projectMany ((Reads.input _).map hf) hn
  exact (Coords.current.holds hs).congr fun p => (es p _).trans (forall_congr' fun x => he (p,x))

#print axioms projectMany
#print axioms Says.allTuple
end CubicMin.Machine.QE
