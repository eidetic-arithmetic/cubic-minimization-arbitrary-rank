import CubicQReindex

/-! Total graph decoding by a unique-value rule. This lets constructor programs work on every input code, including ill-formed formulas. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical

variable {A B C : Zone}

def UniqueAt (P : ℝ → Prop) (x : ℝ) := P x ∧ ∀ y, P y → y = x
def describe (P : ℝ → Prop) := if h : ∃ x, UniqueAt P x then h.choose else (0:ℝ)

theorem describe_eq {P : ℝ → Prop} {x : ℝ} (h : UniqueAt P x) : describe P = x := by
  unfold describe
  split
  · rename_i e
    exact h.2 _ e.choose_spec.1
  · rename_i e
    exact (e ⟨x,h⟩).elim

theorem describe_iff (P : ℝ → Prop) (x : ℝ) : describe P = x ↔
    UniqueAt P x ∨ (x = 0 ∧ ¬∃ t, UniqueAt P t) := by
  by_cases h : ∃ t, UniqueAt P t
  · simp only [h,not_true_eq_false,and_false,or_false]
    refine ⟨?_,describe_eq⟩
    rintro rfl
    rw [describe,dite_eq_left h]
    exact h.choose_spec
  · have hx : ¬UniqueAt P x := fun hx => h ⟨x,hx⟩
    simp [hx,h,describe,eq_comm]

def rel (c : Code) (v : Input) (x : ℝ) := holds (push x v) c
def eval (c : Code) (v : Input) : ℝ := describe (rel c v)

variable {c : A → Code} {w : A → Input} {x : A → ℝ}

theorem Says.uniqueAt {P : A → ℝ → Prop}
    (h : Says A (fun p => P p (x p)))
    (h' : Says (above A) (fun p => P p.1 p.2)) (hx : Expr A x) :
    Says A (fun p => UniqueAt (P p) (x p)) :=
  h.and (Says.all (A := A) (P := fun p y => P p y → y = x p)
    (h'.imp (Expr.top.eq hx.lift)))

theorem Says.describe {P : A → ℝ → Prop}
    (h : Says A (fun p => P p (x p)))
    (h' : Says (above A) (fun p => P p.1 p.2))
    (h'' : Says (above (above A)) (fun p => P p.1.1 p.2)) (hx : Expr A x) :
    Says A (fun p => QE.describe (P p) = x p) := by
  have hu := Says.uniqueAt (P := P) h h' hx
  have hv := Says.uniqueAt (A := above A) (P := fun p => P p.1) h' h'' Expr.top
  have he := Says.ex (A := A) (P := fun p => UniqueAt (P p)) hv
  exact (hu.or ((hx.eq Expr.zero).and he.no)).congr fun _ => (describe_iff ..).symm

theorem Coords.eval (h : Coords A w) (hc : Seen A c) (hx : Expr A x) :
    Says A (fun p => QE.eval (c p) (w p) = x p) :=
  Says.describe (P := fun p => rel (c p) (w p)) ((h.push hx).holds hc)
    ((h.lift.push Expr.top).holds (previous hc))
    ((h.lift.lift.push Expr.top).holds (previous (previous hc))) hx

theorem program_eval {P : A → ℝ → Prop} {f : A → ℝ}
    (h : Says (above A) (fun p => P p.1 p.2)) (he : ∀ p x, P p x ↔ f p = x) :
    ∃ g : ℕ → Code, Computable g ∧ ∀ p, eval (g (A.data p)) (A.env p) = f p := by
  obtain ⟨g,hg,eg⟩ := h.program
  refine ⟨g,hg,fun p => describe_eq ?_⟩
  have hv (x) : rel (g (A.data p)) (A.env p) x ↔ f p = x := (eg (p,x)).trans (he p x)
  exact ⟨(hv _).mpr rfl,fun x hx => ((hv x).mp hx).symm⟩

#print axioms describe_iff
#print axioms Coords.eval
#print axioms program_eval
end CubicMin.Machine.QE
