import IntegerMonoidCover

/-! Pullback of the original sparse cubic through the monoid cover in Lemma 2.1.
An orthant optimizer on at most R variables gives an optimizer for arbitrary
ambient dimension when the recession span has dimension at most R. -/
namespace CubicOrthantReduction
open CubicPolyhedra RationalProjection IntegerMonoidCover IntegerLineOptimizer

theorem vector_get {n : ℕ} (vs : List (Point n)) (j : Fin vs.length) :
    vectors vs j=realVec (vs.get j) := by
  induction vs with
  | nil => exact j.elim0
  | cons v vs ih => exact Fin.cases rfl (fun k => ih k) j

theorem param_sum {n : ℕ} (a : Point n) (vs : List (Point n)) (k : Fin vs.length → ℕ) (i : Fin n) :
    param a vs k i = a i + ∑ j,(k j:ℤ)*(vs.get j) i := by
  induction vs with
  | nil => simp [param]
  | cons v vs ih =>
    change _ = a i+∑ j : Fin (vs.length+1),(k j:ℤ)*((v::vs).get j) i
    rw [Fin.sum_univ_succ]
    change (param a vs (Fin.tail k)) i+(k ⟨0,by simp⟩:ℤ)*v i =
      a i + ((k ⟨0,by simp⟩:ℤ)*v i + ∑ j, (Fin.tail k j:ℤ)*(vs.get j) i)
    rw [ih]; ring

theorem param_injective {n : ℕ} (c : Cell n) (h : LinearIndependent ℝ (vectors c.rays)) :
    Function.Injective (param c.anchor c.rays) := by
  intro k l he
  have ht : (∑ j,(k j:ℝ) • vectors c.rays j) = ∑ j,(l j:ℝ) • vectors c.rays j := by
    ext i
    have hh := congrFun he i
    rw [param_sum,param_sum,add_right_inj] at hh
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vector_get,realVec]
    exact_mod_cast hh
  have hh := (Fintype.linearIndependent_iffₛ.1 h) _ _ ht
  funext i; exact_mod_cast hh i

abbrev Factor (n : ℕ) := ℚ × Option (Fin n)

def factorValue {n : ℕ} (x : Point n) : Option (Fin n) → ℚ
  | none => 1
  | some i => x i

def factors {n : ℕ} (c : Cell n) (i : Fin n) : List (Factor c.rays.length) :=
  ((c.anchor i:ℚ),none) :: (List.finRange c.rays.length).map (fun j => (((c.rays.get j) i:ℚ),some j))

def intPoint {n : ℕ} (z : Fin n → ℕ) : Point n := fun i => z i

theorem factor_sum {n : ℕ} (c : Cell n) (i : Fin n) (z : Fin c.rays.length → ℕ) :
    ((factors c i).map (fun t => t.1*factorValue (intPoint z) t.2)).sum =
      (param c.anchor c.rays z i:ℚ) := by
  rw [param_sum]
  simp only [factors,List.map_cons,List.map_map,Function.comp_def,List.sum_cons,factorValue,
    mul_one,intPoint,Int.cast_natCast,Int.cast_add,Int.cast_sum,Int.cast_mul]
  congr 1
  rw [← List.sum_ofFn,← List.ofFn_eq_map]
  apply congrArg List.sum; apply congrArg List.ofFn; funext j; ring

/-- A choice of up to three factors is a monomial of the existing input type. -/
def term {n : ℕ} : Option (Fin n) → Option (Fin n) → Option (Fin n) → Monomial n
  | none,none,none => .constant
  | some i,none,none | none,some i,none | none,none,some i => .linear i
  | some i,some j,none | some i,none,some j | none,some i,some j => .quadratic i j
  | some i,some j,some k => .cubic i j k

theorem term_value {n : ℕ} (x : Point n) (i j k : Option (Fin n)) :
    (term i j k).eval x = factorValue x i*factorValue x j*factorValue x k := by
  cases i <;> cases j <;> cases k <;> simp [term,factorValue,Monomial.eval]

def expand3 {n : ℕ} (c : ℚ) (a b d : List (Factor n)) : Objective n :=
  a.flatMap fun i => b.flatMap fun j => d.map fun k =>
    (c*i.1*j.1*k.1,term i.2 j.2 k.2)

theorem eval_append {n : ℕ} (a b : Objective n) (x : Point n) :
    evaluate (a++b) x=evaluate a x+evaluate b x := by simp [evaluate]

theorem expand3_eval {n : ℕ} (c : ℚ) (x : Point n) (a b d : List (Factor n)) :
    evaluate (expand3 c a b d) x = c*(a.map (fun t => t.1*factorValue x t.2)).sum*
      (b.map (fun t => t.1*factorValue x t.2)).sum*(d.map (fun t => t.1*factorValue x t.2)).sum := by
  induction a with
  | nil => simp [expand3,evaluate]
  | cons i a ih =>
    have row : evaluate ((b.flatMap fun j => d.map fun k =>
        (c*i.1*j.1*k.1,term i.2 j.2 k.2)) : Objective n) x =
        c*(i.1*factorValue x i.2)*(b.map (fun t => t.1*factorValue x t.2)).sum*
        (d.map (fun t => t.1*factorValue x t.2)).sum := by
      clear ih
      induction b with
      | nil => simp [evaluate]
      | cons j b ihb =>
        have inner : evaluate (d.map (fun k => (c*i.1*j.1*k.1,term i.2 j.2 k.2))) x =
            c*(i.1*factorValue x i.2)*(j.1*factorValue x j.2)*(d.map (fun t => t.1*factorValue x t.2)).sum := by
          clear ihb
          induction d with
          | nil => simp [evaluate]
          | cons k d ihd =>
            simp only [evaluate,List.map_cons,List.sum_cons,List.map_map,Function.comp_def] at ihd ⊢
            rw [ihd,term_value]; ring
        simp only [List.flatMap_cons,List.map_cons,List.sum_cons]
        rw [eval_append,inner,ihb]; ring
    simp only [expand3,List.flatMap_cons,List.map_cons,List.sum_cons]
    rw [eval_append,row]
    change _ + evaluate (expand3 c a b d) x = _
    rw [ih]; ring

def unitFactor (n : ℕ) : List (Factor n) := [(1,none)]
def expandTerm {n : ℕ} (p : Cell n) (c : ℚ) : Monomial n → Objective p.rays.length
  | .constant => [(c,.constant)]
  | .linear i => expand3 c (factors p i) (unitFactor _) (unitFactor _)
  | .quadratic i j => expand3 c (factors p i) (factors p j) (unitFactor _)
  | .cubic i j k => expand3 c (factors p i) (factors p j) (factors p k)

def pullback {n : ℕ} (c : Cell n) (f : Objective n) : Objective c.rays.length :=
  f.flatMap (fun t => expandTerm c t.1 t.2)

theorem pullback_eval {n : ℕ} (c : Cell n) (f : Objective n) (z : Fin c.rays.length → ℕ) :
    evaluate (pullback c f) (intPoint z) = evaluate f (param c.anchor c.rays z) := by
  induction f with
  | nil => simp [pullback,evaluate]
  | cons t ts ih =>
    rcases t with ⟨q,m⟩
    change evaluate (expandTerm c q m++pullback c ts) (intPoint z) =
      q*m.eval (param c.anchor c.rays z)+evaluate ts (param c.anchor c.rays z)
    rw [eval_append,ih]
    congr 1
    cases m with
    | constant => simp [expandTerm,evaluate,Monomial.eval]
    | linear i =>
      rw [expandTerm,expand3_eval,factor_sum]
      simp [unitFactor,factorValue,Monomial.eval]
    | quadratic i j =>
      rw [expandTerm,expand3_eval,factor_sum,factor_sum]
      simp [unitFactor,factorValue,Monomial.eval]; ring
    | cubic i j k => simp [expandTerm,expand3_eval,factor_sum,Monomial.eval]; ring

abbrev OrthantSolver := (k : ℕ) → Objective k → Answer (Fin k → ℕ)

def onCells {n : ℕ} (run : OrthantSolver) (f : Objective n) : List (Cell n) → Answer (Point n)
  | [] => .empty
  | c::cs => merge (evaluate f)
     (transport (param c.anchor c.rays) (run c.rays.length (pullback c f))) (onCells run f cs)

theorem onCells_correct {n R : ℕ} (run : OrthantSolver)
    (hr : ∀ k≤R,∀ f,Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (run k f))
    (f : Objective n) (cs : List (Cell n)) (hb : ∀ c∈cs,c.rays.length≤R) :
    Correct (evaluate f) (fun x => ∃ c∈cs,c.contains x) (onCells run f cs) := by
  induction cs with
  | nil => simp [onCells,Correct]
  | cons c cs ih =>
    have h := hr _ (hb c List.mem_cons_self) (pullback c f)
    have hc : Correct (evaluate f) (fun x => c.contains x)
        (transport (param c.anchor c.rays) (run c.rays.length (pullback c f))) := by
      apply transport_correct (D:=fun _ => True)
      · simpa only [pullback_eval] using h
      · intro x; simp only [Cell.contains,true_and]
    have ht := ih (fun c hh => hb c (List.mem_cons_of_mem _ hh))
    convert merge_correct hc ht using 2
    simp [List.mem_cons,or_and_right,exists_or]

def solve {n : ℕ} (run : OrthantSolver) (f : Objective n) (A : List (Inequality n)) :=
  onCells run f (cover A)

/-- The reduction following Lemma 2.1. An exact optimizer only needs to solve
orthants of dimension at most R to handle all H-polyhedra of that recession
rank, and the returned minimizing point is in the original coordinates. -/
theorem solve_correct {n R : ℕ} (run : OrthantSolver)
    (hr : ∀ k≤R,∀ f,Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (run k f))
    (f : Objective n) (A : List (Inequality n)) (hA : OneRecessionDirection.rank A≤R) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve run f A) := by
  have cs := cover_correct A
  have h := onCells_correct run hr f (cover A) (fun c hc => ((cs.1 c hc).2.2.2).trans hA)
  simpa only [solve,← cs.2] using h

end CubicOrthantReduction
