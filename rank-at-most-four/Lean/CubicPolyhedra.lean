import IntegerLineOptimizer
import RationalProjection
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.MvPolynomial.Eval

/-! Rational cubic objectives in sparse coordinates, restriction to arbitrary
integer lines, and enumeration of a finite family of such lines on the original
H-polyhedron. Every returned lattice point is checked against its input rows. -/
namespace CubicPolyhedra

open IntegerLineOptimizer RationalProjection
abbrev Point (n : ℕ) := Fin n → ℤ

inductive Monomial (n : ℕ)
  | constant
  | linear (i : Fin n)
  | quadratic (i j : Fin n)
  | cubic (i j k : Fin n)
deriving DecidableEq, Repr

abbrev Objective (n : ℕ) := List (ℚ × Monomial n)

def Monomial.eval {n : ℕ} (m : Monomial n) (x : Point n) : ℚ :=
  match m with
  | .constant => 1
  | .linear i => x i
  | .quadratic i j => (x i : ℚ)*x j
  | .cubic i j k => (x i : ℚ)*x j*x k

def evaluate {n : ℕ} (f : Objective n) (x : Point n) : ℚ :=
  (f.map fun (c,m) => c*m.eval x).sum

noncomputable def Monomial.asPolynomial {n : ℕ} (m : Monomial n) : MvPolynomial (Fin n) ℚ :=
  match m with
  | .constant => 1
  | .linear i => MvPolynomial.X i
  | .quadratic i j => MvPolynomial.X i * MvPolynomial.X j
  | .cubic i j k => MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k

noncomputable def asPolynomial {n : ℕ} (f : Objective n) : MvPolynomial (Fin n) ℚ :=
  (f.map fun (c,m) => MvPolynomial.C c * m.asPolynomial).sum

theorem polynomial_semantics {n : ℕ} (f : Objective n) (x : Point n) :
    MvPolynomial.eval (fun i => (x i : ℚ)) (asPolynomial f) = evaluate f x := by
  have h (m : Monomial n) :
      MvPolynomial.eval (fun i => (x i : ℚ)) m.asPolynomial = m.eval x := by
    cases m <;> simp [Monomial.asPolynomial,Monomial.eval]
  induction f with
  | nil => simp [asPolynomial,evaluate]
  | cons q qs ih =>
    rcases q with ⟨c,m⟩
    simp only [asPolynomial,evaluate,List.map_cons,List.sum_cons,map_add,map_mul,
      MvPolynomial.eval_C,h] at ih ⊢
    rw [ih]

def line {n : ℕ} (a v : Point n) (t : ℤ) : Point n := fun i => a i+t*v i

def Monomial.onLine {n : ℕ} (m : Monomial n) (a v : Point n) : RatCubic :=
  match m with
  | .constant => ⟨0,0,0,1⟩
  | .linear i => ⟨0,0,v i,a i⟩
  | .quadratic i j => ⟨0,(v i:ℚ)*v j,(a i:ℚ)*v j+(v i:ℚ)*a j,(a i:ℚ)*a j⟩
  | .cubic i j k => ⟨(v i:ℚ)*v j*v k,
      (a i:ℚ)*v j*v k+(v i:ℚ)*a j*v k+(v i:ℚ)*v j*a k,
      (a i:ℚ)*a j*v k+(a i:ℚ)*v j*a k+(v i:ℚ)*a j*a k,(a i:ℚ)*a j*a k⟩

def addTerm (r : ℚ) (p q : RatCubic) : RatCubic :=
  ⟨r*p.a+q.a,r*p.b+q.b,r*p.c+q.c,r*p.d+q.d⟩

def onLine {n : ℕ} (f : Objective n) (a v : Point n) : RatCubic :=
  f.foldr (fun (r,m) p => addTerm r (m.onLine a v) p) ⟨0,0,0,0⟩

theorem restrict_eval {n : ℕ} (f : Objective n) (a v : Point n) (t : ℤ) :
    (onLine f a v).eval t=evaluate f (line a v t) := by
  have h (m : Monomial n) : (m.onLine a v).eval t=m.eval (line a v t) := by
    cases m <;> simp only [RatCubic.eval,Monomial.onLine,Monomial.eval,line,Int.cast_add,
      Int.cast_mul] <;> ring
  induction f with
  | nil => simp [onLine,RatCubic.eval,evaluate]
  | cons q qs ih =>
    rcases q with ⟨r,m⟩
    change (addTerm r (m.onLine a v) (onLine qs a v)).eval t = r*m.eval (line a v t)+evaluate qs (line a v t)
    rw [← h,← ih]
    simp only [RatCubic.eval,addTerm]; ring

def rational {n : ℕ} (a : Point n) : Fin n → ℚ := fun i => a i
def restrictRow {n : ℕ} (a v : Point n) (r : Inequality n) : IntegerLineOptimizer.Row :=
  ⟨dot r.coeff (rational v),r.rhs-dot r.coeff (rational a)⟩

theorem restrict_domain {n : ℕ} (A : List (Inequality n)) (a v : Point n) (t : ℤ) :
    (∀ r ∈ A.map (restrictRow a v), r.holds t) ↔ inPoly A (rational (line a v t)) := by
  simp only [List.forall_mem_map,inPoly,IntegerLineOptimizer.Row.holds,restrictRow]
  have h (b : Fin n → ℚ) : dot b (rational (line a v t)) =
      dot b (rational a) + dot b (rational v)*(t:ℚ) := by
    simp only [dot,rational,line,Int.cast_add,Int.cast_mul,mul_add,Finset.sum_add_distrib,
      Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intros; ring
  simp only [h,le_sub_iff_add_le,add_comm]

def solveLine {n : ℕ} (f : Objective n) (A : List (Inequality n)) (a v : Point n) :
    Answer (Point n) := transport (line a v) (solve (onLine f a v) (A.map (restrictRow a v)))

theorem solveLine_correct {n : ℕ} (f : Objective n) (A : List (Inequality n)) (a v : Point n) :
    Correct (evaluate f) (fun x => inPoly A (rational x) ∧ ∃ t, line a v t=x) (solveLine f A a v) := by
  apply transport_correct (D := fun t => ∀ r ∈ A.map (restrictRow a v), r.holds t)
  · have h := solve_correct (onLine f a v) (A.map (restrictRow a v))
    have h' : Correct (onLine f a v).eval (fun t => ∀ r ∈ A.map (restrictRow a v), r.holds t)
        (solve (onLine f a v) (A.map (restrictRow a v))) := by
      cases he : solve (onLine f a v) (A.map (restrictRow a v)) <;> rwa [he] at h
    simpa only [← restrict_eval] using h'
  · intro y
    constructor
    · rintro ⟨hy,t,rfl⟩; exact ⟨t,(restrict_domain ..).2 hy,rfl⟩
    · rintro ⟨t,ht,rfl⟩; exact ⟨(restrict_domain ..).1 ht,⟨t,rfl⟩⟩

def boxPoints : (n B : ℕ) → List (Point n)
  | 0,_ => [Fin.elim0]
  | n+1,B => (List.range (2*B+1)).flatMap (fun (k : ℕ) =>
      (boxPoints n B).map (Fin.cons ((k:ℤ)-B)))

theorem boxPoints_spec {n B : ℕ} (x : Point n) :
    x ∈ boxPoints n B ↔ ∀ i, |x i| ≤ (B : ℤ) := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ n ih =>
    constructor
    · intro hx
      obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      have hk' := List.mem_range.mp hk
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero,abs_le]; omega
      · exact (ih a).1 ha j
    · intro hx
      have hx₀ := abs_le.mp (hx 0)
      let k := (x 0+B).toNat
      apply List.mem_flatMap.mpr
      refine ⟨k,List.mem_range.mpr (by dsimp [k]; omega),?_⟩
      apply List.mem_map.mpr
      refine ⟨Fin.tail x,(ih _).2 (fun i => hx i.succ),?_⟩
      rw [show (k:ℤ)-B=x 0 by dsimp [k]; omega,Fin.cons_self_tail]

def solveLines {n : ℕ} (f : Objective n) (A : List (Inequality n)) (v : Point n) :
    List (Point n) → Answer (Point n)
  | [] => .empty
  | a::as => merge (evaluate f) (solveLine f A a v) (solveLines f A v as)

theorem solveLines_correct {n : ℕ} (f : Objective n) (A : List (Inequality n))
    (v : Point n) (as : List (Point n)) : Correct (evaluate f)
    (fun x => inPoly A (rational x) ∧ ∃ a ∈ as, ∃ t, line a v t=x) (solveLines f A v as) := by
  induction as with
  | nil => simp [solveLines,Correct]
  | cons a as ih =>
    have h := merge_correct (solveLine_correct f A a v) ih
    convert h using 2
    simp only [List.mem_cons,exists_eq_or_imp]
    tauto

def solveBoxLines {n : ℕ} (f : Objective n) (A : List (Inequality n)) (v : Point n) (B : ℕ) :=
  solveLines f A v (boxPoints n B)

theorem solveBoxLines_correct {n : ℕ} (f : Objective n) (A : List (Inequality n))
    (v : Point n) (B : ℕ) (hcover : ∀ x : Point n, inPoly A (rational x) →
      ∃ a : Point n, (∀ i, |a i| ≤ (B : ℤ)) ∧ ∃ t, line a v t=x) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solveBoxLines f A v B) := by
  convert solveLines_correct f A v (boxPoints n B) using 2
  rename_i x
  simp only [boxPoints_spec]
  exact ⟨fun hx => ⟨hx,hcover x hx⟩,And.left⟩

end CubicPolyhedra
