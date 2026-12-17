import BinaryQuadraticMinimum
import QuadraticPullback

/-! Exact minimization of rational quadratics through recession dimension two.
The binary fiber solver treats all six quadratic coefficients on a quadrant.
Unused coordinates pad orthants of dimensions zero and one. -/
namespace QuadraticOrthantTwo
open CubicPolyhedra RationalProjection CubicOrthantReduction IntegerLineOptimizer
open IntegerMonoidCover

def index {n : ℕ} (i : Fin n) : Fin 2 := if i.val = 0 then 0 else 1

def project {n : ℕ} (x : Point 2) : Fin n → ℕ := fun i => (x (index i)).toNat

def pad {n : ℕ} (z : Fin n → ℕ) : Point 2 :=
  fun i => if h : i.val<n then (z ⟨i.val,h⟩ : ℤ) else 0

theorem pad_nonnegative {n : ℕ} (z : Fin n → ℕ) (i : Fin 2) : 0 ≤ pad z i := by
  unfold pad; split <;> positivity

theorem project_pad {n : ℕ} (hn : n≤2) (z : Fin n → ℕ) : project (pad z)=z := by
  funext i
  have hi : (index i).val=i.val := by
    have h := i.isLt
    by_cases hz : i.val=0
    · simp [index,hz]
    · have h1 : i.val=1 := by omega
      simp [index,hz,h1]
  have hj : (index i).val<n := hi ▸ i.isLt
  simp only [project,pad,dif_pos hj,Int.toNat_natCast]
  congr 1
  exact Fin.ext hi

/-- Insert one coefficient into the corresponding binary quadratic coefficient. -/
def addTerm {n : ℕ} (q : ℚ) (m : Monomial n) (p : BinaryQuadraticMinimum.Data) :
    BinaryQuadraticMinimum.Data :=
  match m with
  | .constant => {p with tail.d := p.tail.d+q}
  | .linear i => if i.val=0 then {p with c := p.c+q} else {p with tail.c := p.tail.c+q}
  | .quadratic i j =>
    if i.val=0 then
      if j.val=0 then {p with A := p.A+q} else {p with b := p.b+q}
    else
      if j.val=0 then {p with b := p.b+q} else {p with tail.b := p.tail.b+q}
  | .cubic .. => p

def collect {n : ℕ} : Objective n → BinaryQuadraticMinimum.Data
  | [] => ⟨0,0,0,⟨0,0,0,0⟩⟩
  | (q,m)::ts => addTerm q m (collect ts)

theorem addTerm_eval {n : ℕ} (q : ℚ) (m : Monomial n) (p : BinaryQuadraticMinimum.Data)
    (x : Point 2) (hm : ∀ i j k,m≠.cubic i j k) :
    (addTerm q m p).value (x 0) (x 1) =
      q*m.eval (fun i => x (index i)) + p.value (x 0) (x 1) := by
  cases m with
  | constant => simp [addTerm,BinaryQuadraticMinimum.Data.value,RatCubic.eval,Monomial.eval]; ring
  | linear i => by_cases hi : i.val=0 <;>
      simp [addTerm,BinaryQuadraticMinimum.Data.value,RatCubic.eval,Monomial.eval,index,hi] <;> ring
  | quadratic i j => by_cases hi : i.val=0 <;> by_cases hj : j.val=0 <;>
      simp [addTerm,BinaryQuadraticMinimum.Data.value,RatCubic.eval,Monomial.eval,index,hi,hj] <;> ring
  | cubic i j k => exact (hm i j k rfl).elim

theorem collect_eval {n : ℕ} (f : Objective n) (x : Point 2)
    (hf : ∀ t∈f,∀ i j k,t.2≠.cubic i j k) :
    evaluate (collect f).poly x = evaluate f (fun i => x (index i)) := by
  rw [BinaryQuadraticMinimum.poly_eval]
  induction f with
  | nil => simp [collect,BinaryQuadraticMinimum.Data.value,RatCubic.eval,evaluate]
  | cons t ts ih =>
    rcases t with ⟨q,m⟩
    change (addTerm q m (collect ts)).value _ _ = q*m.eval _+evaluate ts _
    rw [addTerm_eval _ _ _ _ (hf _ List.mem_cons_self),ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

def run : OrthantSolver := fun _ f => transport project (BinaryQuadraticMinimum.solve (collect f))

theorem run_correct {n : ℕ} (hn : n≤2) (f : Objective n)
    (hf : ∀ t∈f,∀ i j k,t.2≠.cubic i j k) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (run n f) := by
  let D : Point 2 → Prop := fun x => 0≤x 0 ∧ 0≤x 1
  have he (x : Point 2) (hx : D x) :
      evaluate (collect f).poly x = evaluate f (intPoint (project x)) := by
    rw [collect_eval f x hf]
    congr 1; funext i
    have hi : 0≤x (index i) := by unfold index; split <;> first | exact hx.1 | exact hx.2
    exact (Int.toNat_of_nonneg hi).symm
  have h := BinaryQuadraticMinimum.solve_correct (collect f)
  apply transport_correct (D:=D)
  · cases ha : BinaryQuadraticMinimum.solve (collect f) with
    | empty => simpa only [ha] using h
    | unbounded =>
      rw [ha] at h
      intro B
      obtain ⟨x,hx,hB⟩ := h B
      exact ⟨x,hx,(he x hx).symm.trans_lt hB⟩
    | minimum x =>
      rw [ha] at h
      exact ⟨h.1,fun y hy => (he x h.1).symm.le.trans ((h.2 y hy).trans (he y hy).le)⟩
  · intro z
    exact ⟨fun _ => ⟨pad z,⟨pad_nonnegative z _,pad_nonnegative z _⟩,project_pad hn z⟩,fun _ => trivial⟩

/-- The local solver is required to work only on the pullbacks of this input. -/
theorem onCells_correct {n : ℕ} (f : Objective n) (hf : QuadraticPullback.IsQuadratic f)
    (cs : List (Cell n)) (hb : ∀ c∈cs,c.rays.length≤2) :
    Correct (evaluate f) (fun x => ∃ c∈cs,c.contains x) (onCells run f cs) := by
  induction cs with
  | nil => simp [onCells,Correct]
  | cons c cs ih =>
    have hq := QuadraticPullback.pullback_quadratic c f hf
    have h := run_correct (hb c List.mem_cons_self) (pullback c f) (by
      intro t ht i j k he
      have hm := hq t ht
      rw [he] at hm
      exact hm)
    have hc : Correct (evaluate f) (fun x => c.contains x)
        (transport (param c.anchor c.rays) (run c.rays.length (pullback c f))) := by
      apply transport_correct (D:=fun _ => True)
      · simpa only [pullback_eval] using h
      · intro x; simp only [Cell.contains,true_and]
    have ht := ih (fun c hh => hb c (List.mem_cons_of_mem _ hh))
    convert merge_correct hc ht using 2
    simp [List.mem_cons,or_and_right,exists_or]

def minimize {n : ℕ} (f : Objective n) (A : List (Inequality n)) : Answer (Point n) :=
  CubicOrthantReduction.solve run f A

/-- Exact minimization for every sparse rational quadratic on every rational
polyhedron of real recession dimension at most two, in its original lattice. -/
theorem minimize_correct {n : ℕ} (f : Objective n) (hf : QuadraticPullback.IsQuadratic f)
    (A : List (Inequality n)) (hA : OneRecessionDirection.rank A≤2) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (minimize f A) := by
  have cs := cover_correct A
  have h := onCells_correct f hf (cover A) (fun c hc => ((cs.1 c hc).2.2.2).trans hA)
  simpa only [minimize,CubicOrthantReduction.solve,← cs.2] using h

/-- Choose strict or weak comparison to a rational level. -/
def below (strict : Bool) (v b : ℚ) : Bool :=
  if strict then decide (v<b) else decide (v≤b)

def sublevel {n : ℕ} (f : Objective n) (A : List (Inequality n)) (strict : Bool) (b : ℚ) : Bool :=
  match minimize f A with
  | .empty => false
  | .unbounded => true
  | .minimum x => below strict (evaluate f x) b

/-- Lemma 2.2 for rational coefficients and recession rank at most two, with
any rational threshold and both strict and weak comparisons. -/
theorem sublevel_correct {n : ℕ} (f : Objective n) (hf : QuadraticPullback.IsQuadratic f)
    (A : List (Inequality n)) (hA : OneRecessionDirection.rank A≤2) (strict : Bool) (b : ℚ) :
    sublevel f A strict b = true ↔ ∃ x, inPoly A (rational x) ∧
      (if strict then evaluate f x<b else evaluate f x≤b) := by
  have h := minimize_correct f hf A hA
  unfold sublevel
  cases ha : minimize f A with
  | empty =>
    rw [ha] at h
    constructor
    · intro h'; contradiction
    · rintro ⟨x,hx,_⟩; exact (h x hx).elim
  | unbounded =>
    rw [ha] at h
    obtain ⟨x,hx,hb⟩ := h b
    exact ⟨fun _ => ⟨x,hx,by cases strict <;> simp [hb,hb.le]⟩,fun _ => rfl⟩
  | minimum x =>
    rw [ha] at h
    cases strict <;> simp only [below,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq]
    · exact ⟨fun hx => ⟨x,h.1,hx⟩,fun ⟨y,hy,hb⟩ => (h.2 y hy).trans hb⟩
    · exact ⟨fun hx => ⟨x,h.1,hx⟩,fun ⟨y,hy,hb⟩ => (h.2 y hy).trans_lt hb⟩

/-- Run on an arbitrary sparse encoding of a polynomial of degree at most two.
Cancelling degree-three terms may occur in the input. -/
def solve {n : ℕ} (f : Objective n) (A : List (Inequality n)) : Answer (Point n) :=
  minimize (QuadraticPullback.quadraticPart f) A

theorem solve_correct {n : ℕ} (f : Objective n) (hf : (asPolynomial f).totalDegree≤2)
    (A : List (Inequality n)) (hA : OneRecessionDirection.rank A≤2) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve f A) := by
  have he : evaluate (QuadraticPullback.quadraticPart f)=evaluate f :=
    funext (QuadraticPullback.quadraticPart_eval f hf)
  simpa only [solve,he] using
    minimize_correct _ (QuadraticPullback.quadraticPart_low f) A hA

def test {n : ℕ} (f : Objective n) (A : List (Inequality n)) (strict : Bool) (b : ℚ) : Bool :=
  sublevel (QuadraticPullback.quadraticPart f) A strict b

theorem test_correct {n : ℕ} (f : Objective n) (hf : (asPolynomial f).totalDegree≤2)
    (A : List (Inequality n)) (hA : OneRecessionDirection.rank A≤2) (strict : Bool) (b : ℚ) :
    test f A strict b = true ↔ ∃ x, inPoly A (rational x) ∧
      (if strict then evaluate f x<b else evaluate f x≤b) := by
  simpa only [test,QuadraticPullback.quadraticPart_eval f hf] using
    sublevel_correct _ (QuadraticPullback.quadraticPart_low f) A hA strict b

/-- Check both the semantic degree and the dimensions of the actual cover.
An input certificate need not be provided by the caller. -/
def checkedSolve {n : ℕ} (f : Objective n) (A : List (Inequality n)) : Option (Answer (Point n)) :=
  if QuadraticPullback.degreeTest f then
    let cs := cover A
    if cs.all (fun c => decide (c.rays.length≤2)) then
      some (onCells run (QuadraticPullback.quadraticPart f) cs)
    else none
  else none

theorem checkedSolve_sound {n : ℕ} (f : Objective n) (A : List (Inequality n))
    {a : Answer (Point n)} (ha : checkedSolve f A=some a) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) a := by
  by_cases hd : QuadraticPullback.degreeTest f=true
  · by_cases hc : (cover A).all (fun c => decide (c.rays.length≤2))=true
    · simp only [checkedSolve,hd,hc,if_true,Option.some.injEq] at ha
      subst a
      have h := onCells_correct _ (QuadraticPullback.quadraticPart_low f) (cover A)
        (by simpa only [List.all_eq_true,decide_eq_true_eq] using hc)
      have he : evaluate (QuadraticPullback.quadraticPart f)=evaluate f :=
        funext (QuadraticPullback.quadraticPart_eval f ((QuadraticPullback.degreeTest_correct f).1 hd))
      simpa only [← (cover_correct A).2,he] using h
    · simp [checkedSolve,hd,hc] at ha
  · simp [checkedSolve,hd] at ha

theorem checkedSolve_complete {n : ℕ} (f : Objective n) (hf : (asPolynomial f).totalDegree≤2)
    (A : List (Inequality n)) (hA : OneRecessionDirection.rank A≤2) :
    checkedSolve f A=some (solve f A) := by
  have h : (cover A).all (fun c => decide (c.rays.length≤2))=true := by
    apply List.all_eq_true.mpr
    intro c hc
    exact decide_eq_true (((cover_correct A).1 c hc).2.2.2.trans hA)
  simp only [checkedSolve,(QuadraticPullback.degreeTest_correct f).2 hf,h,if_true]
  rfl

/-- Optional solver for an individual pullback. Its ambient source may be a
genuine cubic whose cubic part vanishes on this cell. -/
def checkedOrthant (k : ℕ) (f : Objective k) : Option (Answer (Fin k → ℕ)) :=
  if k≤2 ∧ QuadraticPullback.degreeTest f=true then
    some (run k (QuadraticPullback.quadraticPart f))
  else none

theorem checkedOrthant_sound {k : ℕ} (f : Objective k) {a : Answer (Fin k → ℕ)}
    (ha : checkedOrthant k f=some a) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) a := by
  unfold checkedOrthant at ha
  split at ha
  · rename_i h
    cases ha
    have he := QuadraticPullback.quadraticPart_eval f ((QuadraticPullback.degreeTest_correct f).1 h.2)
    have hn : ∀ t∈QuadraticPullback.quadraticPart f,∀ i j k,t.2≠.cubic i j k := by
      intro t ht i j k heq
      have hh := QuadraticPullback.quadraticPart_low f t ht
      rw [heq] at hh
      exact hh
    simpa only [he] using run_correct h.1 _ hn
  · contradiction

def cellwise {n : ℕ} (f : Objective n) : List (Cell n) → Option (Answer (Point n))
  | [] => some .empty
  | c::cs => do
    let a ← checkedOrthant c.rays.length (pullback c f)
    let b ← cellwise f cs
    return merge (evaluate f) (transport (param c.anchor c.rays) a) b

theorem cellwise_sound {n : ℕ} (f : Objective n) (cs : List (Cell n)) {a : Answer (Point n)}
    (ha : cellwise f cs=some a) :
    Correct (evaluate f) (fun x => ∃ c∈cs,c.contains x) a := by
  induction cs generalizing a with
  | nil => simp only [cellwise,Option.some.injEq] at ha; subst a; simp [Correct]
  | cons c cs ih =>
    cases he : checkedOrthant c.rays.length (pullback c f) with
    | none => simp [cellwise,he] at ha
    | some u =>
      cases ht : cellwise f cs with
      | none => simp [cellwise,he,ht] at ha
      | some v =>
        simp [cellwise,he,ht] at ha
        subst a
        have hc : Correct (evaluate f) (fun x => c.contains x)
            (transport (param c.anchor c.rays) u) := by
          apply transport_correct (D:=fun _ => True)
          · simpa only [pullback_eval] using checkedOrthant_sound _ he
          · intro x; simp only [Cell.contains,true_and]
        convert merge_correct hc (ih ht) using 2
        simp [List.mem_cons,or_and_right,exists_or]

def checkedCells {n : ℕ} (f : Objective n) (A : List (Inequality n)) :
    Option (Answer (Point n)) := cellwise f (cover A)

theorem checkedCells_sound {n : ℕ} (f : Objective n) (A : List (Inequality n))
    {a : Answer (Point n)} (ha : checkedCells f A=some a) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) a := by
  simpa only [← (cover_correct A).2] using cellwise_sound f (cover A) ha

theorem cellwise_complete {n : ℕ} (f : Objective n) (cs : List (Cell n))
    (h : ∀ c∈cs, c.rays.length≤2 ∧ (asPolynomial (pullback c f)).totalDegree≤2) :
    ∃ a, cellwise f cs=some a := by
  induction cs with
  | nil => exact ⟨.empty,rfl⟩
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    obtain ⟨a,ha⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp [cellwise,checkedOrthant,hc.1,(QuadraticPullback.degreeTest_correct _).2 hc.2,ha]

end QuadraticOrthantTwo
