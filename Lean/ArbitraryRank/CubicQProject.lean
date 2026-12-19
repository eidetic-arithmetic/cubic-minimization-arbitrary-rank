import CubicQFolds
import CubicQLine

/-! Projection in one real coordinate for sign clauses on encoded integer polynomials. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
open Polynomial
variable {A B C : Zone}

def push (x : ℝ) (v : Input) (i : ℕ) := if i = 0 then x else v (i-1)
def place (v : Input) (i : ℕ) : ℝ[X] := if i = 0 then X else Polynomial.C (v (i-1))
def expandB (v : Input) (w : Block) := (w.map (fun a => (a.map (place v)).prod)).sum
def expand (v : Input) (a : Poly) := expandB v a.1 - expandB v a.2

@[simp] theorem eval_place (v i x) : eval x (place v i) = push x v i := by
  unfold push place
  split <;> simp

@[simp] theorem eval_expandB (v w x) : eval x (expandB v w) = evalB (push x v) w := by
  have h (a : Word) : eval x (a.map (place v)).prod = (a.map (push x v)).prod := by
    induction a with
    | nil => simp
    | cons a l ih => simp [ih]
  induction w with
  | nil => simp [expandB,evalB]
  | cons a l ih =>
    unfold expandB evalB at ih
    simp [expandB,evalB,h,ih]

@[simp] theorem eval_expand (v a x) : eval x (expand v a) = read (push x v) a := by
  simp [expand,read]

theorem Series.place {i : A → ℕ} (hi : Seen A i) :
    Series A (fun p => QE.place (A.env p) (i p)) :=
  branch (Says.natEq hi (Reads.const 0)) variableX
    (const (Expr.input (hi.sub (Reads.const 1))))

theorem Series.expandB {a : A → Block} (h : Seen A a) :
    Series A (fun p => QE.expandB (A.env p) (a p)) := by
  refine listSum (f := fun p (w : Word) => (w.map (QE.place (A.env p))).prod) h ?_
  intro B j w hw
  refine listProd (f := fun p i => QE.place (A.env (j p)) i) hw ?_
  intro D k i hi
  exact (place hi).congr fun p => by rw [j.env,k.env]

theorem Series.expand {a : A → Poly} (h : Seen A a) :
    Series A (fun p => QE.expand (A.env p) (a p)) :=
  (expandB h.fst).sub (expandB h.snd)

def atomAt (c : Clause) (i : ℕ) : Atom := (c[i]?).getD default
theorem project (v : Input) (c : Clause) (x : ℝ) :
    meet (fun i => (atomAt c i).1) (fun i => expand v (atomAt c i).2) c.length x ↔
      pass (push x v) c := by
  rw [meet,pass,List.forall_mem_iff_getElem]
  exact forall_congr' fun i => forall_congr' fun h => by
    simp [atomAt,List.getElem?_eq_getElem h]

theorem Says.project {c : A → Clause} (h : Seen A c) :
    Says A (fun p => ∃ x, pass (push x (A.env p)) (c p)) := by
  have hf : Family A (fun p i => (atomAt (c p) i).1)
      (fun p i => expand (A.env p) (atomAt (c p) i).2) (fun p => (c p).length) := by
    refine ⟨h.length,fun j _ hi _ => ((j.see h).atD hi default).fst,?_⟩
    intro B j i hi _
    exact (Series.expand ((j.see h).atD hi default).snd).congr fun _ => by rw [j.env];rfl
  exact hf.line.congr fun _ => exists_congr fun _ => QE.project _ _ _

#print axioms eval_expand
#print axioms Says.project
end CubicMin.Machine.QE
