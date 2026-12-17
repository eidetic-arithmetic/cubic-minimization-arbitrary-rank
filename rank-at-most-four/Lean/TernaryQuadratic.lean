import TernaryLineDescent
import CertifiedCellOptimizer

/-! Every rational quadratic on a rational H-polyhedron of recession
rank at most three, and the actual quadratic sign oracle for testing a
directional difference of a ternary cubic. -/
namespace TernaryQuadratic
open CubicPolyhedra CubicOrthantReduction IntegerLineOptimizer RationalProjection
open TernarySlices CubicDifferences TernaryLineDescent OneRecessionDirection
open QuadraticPullback IntegerMonoidCover

structure Aff (n : ℕ) where
  a : Fin n → ℚ
  b : ℚ
def Aff.val {n : ℕ} (p : Aff n) (x : Point n) := p.b+dot p.a (rational x)
def Aff.addScale {n : ℕ} (p : Aff n) (c : ℚ) (q : Aff n) : Aff n :=
  ⟨fun i => p.a i+c*q.a i,p.b+c*q.b⟩

theorem addScale_val {n : ℕ} (p q : Aff n) (c : ℚ) (x : Point n) :
    (p.addScale c q).val x = p.val x+c*q.val x := by
  simp only [Aff.addScale,Aff.val,dot,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_add,mul_assoc]
  ring

def jetTerm {n : ℕ} (v : Point n) : Monomial n → Aff n
  | .constant | .cubic .. => ⟨0,0⟩
  | .linear i => ⟨0,v i⟩
  | .quadratic i j =>
    (⟨0,(v i:ℚ)*v j⟩ : Aff n) |>.addScale (v i) ⟨axis j,0⟩ |>.addScale (v j) ⟨axis i,0⟩

def jet {n : ℕ} (f : Objective n) (v : Point n) : Aff n :=
  f.foldr (fun t p => p.addScale t.1 (jetTerm v t.2)) ⟨0,0⟩

theorem jet_value {n : ℕ} (f : Objective n) (v x : Point n) (hf : IsQuadratic f) :
    evaluate (delta f v) x=(jet f v).val x := by
  induction f with
  | nil => simp [delta,jet,evaluate,Aff.val,dot]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change evaluate (scale c (deltaTerm v m)++delta ts v) x=((jet ts v).addScale c (jetTerm v m)).val x
    rw [addScale_val,eval_append,eval_scale,ih (fun t h => hf _ (List.mem_cons_of_mem _ h))]
    have he : evaluate (deltaTerm v m) x=(jetTerm v m).val x := by
      have hm := hf _ List.mem_cons_self
      cases m with
      | constant => simp [deltaTerm,jetTerm,Aff.val,evaluate,dot]
      | linear i => simp [deltaTerm,jetTerm,Aff.val,evaluate,dot,Monomial.eval]
      | quadratic i j =>
        simp only [jetTerm,addScale_val]
        simp [deltaTerm,Aff.val,axis_eval,evaluate,Monomial.eval,rational,dot]
        <;> simp [axis] <;> ring
      | cubic i j k => exact False.elim hm
    rw [he,add_comm]

def toNatPoint {n : ℕ} (x : Point n) : Fin n → ℕ := fun i => (x i).toNat

theorem toNat_correct {n : ℕ} (f : Objective n) {a : Answer (Point n)}
    (h : Correct (evaluate f) nonneg a) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (transport toNatPoint a) := by
  apply transport_correct (D:=nonneg)
  · apply BinaryDegenerateMinimum.correct_on h
    intro x hx
    have he : intPoint (toNatPoint x)=x := funext (fun i => Int.toNat_of_nonneg (hx i))
    rw [he]
  · intro z; exact ⟨fun _ => ⟨intPoint z,fun _ => Int.natCast_nonneg _,by funext i; simp [toNatPoint,intPoint]⟩,fun _ => trivial⟩

def inThree (f : Objective 3) : Answer (Point 3) :=
  let v := axisZ (0 : Fin 3)
  let p := jet f v
  affineFibers f v p.a p.b

theorem inThree_correct (f : Objective 3) (hf : IsQuadratic f) :
    Correct (evaluate f) nonneg (inThree f) := by
  apply affineFibers_correct
  · intro h; have := congrFun h 0; simp [axisZ] at this
  · intro i; simp [axisZ]; split <;> decide
  · exact fun x => jet_value f _ x hf

def binaryRun := RankTwoOrthantTransport.orthant (RankTwoOrthantTransport.fromPairs BinaryCubicOptimizer.solve)
theorem binaryRun_correct (k : ℕ) (h : k≤2) (f : Objective k) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (binaryRun k f) :=
  RankTwoOrthantTransport.orthant_correct _ (RankTwoOrthantTransport.fromPairs_correct _ BinaryCubicOptimizer.solve_correct) k h f

def run : OrthantSolver
  | 3,f => transport toNatPoint (inThree f)
  | k,f => binaryRun k f

theorem run_correct (k : ℕ) (h : k≤3) (f : Objective k) (hf : IsQuadratic f) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (run k f) := by
  interval_cases k
  · exact binaryRun_correct 0 (by decide) f
  · exact binaryRun_correct 1 (by decide) f
  · exact binaryRun_correct 2 (by decide) f
  · exact toNat_correct f (inThree_correct f hf)

theorem onCells_correct {n : ℕ} (f : Objective n) (hf : IsQuadratic f) (cs : List (Cell n))
    (hb : ∀ c∈cs,c.rays.length≤3) :
    Correct (evaluate f) (fun x => ∃ c∈cs,c.contains x) (onCells run f cs) := by
  induction cs with
  | nil => simp [onCells,Correct]
  | cons c cs ih =>
    have h := run_correct _ (hb c List.mem_cons_self) (pullback c f) (pullback_quadratic c f hf)
    have hc : Correct (evaluate f) (fun x => c.contains x)
        (transport (param c.anchor c.rays) (run c.rays.length (pullback c f))) := by
      apply transport_correct (D:=fun _ => True)
      · simpa only [pullback_eval] using h
      · intro x; simp [Cell.contains]
    have ht := ih (fun c hh => hb c (List.mem_cons_of_mem _ hh))
    convert merge_correct hc ht using 2
    simp [List.mem_cons,or_and_right,exists_or]

@[irreducible] def byCover {n : ℕ} (f : Objective n) (A : HPoly n) :=
  CubicOrthantReduction.solve run (quadraticPart f) A

theorem byCover_correct {n : ℕ} (f : Objective n) (hd : (asPolynomial f).totalDegree≤2)
    (A : HPoly n) (hr : rank A≤3) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (byCover f A) := by
  have cs := cover_correct A
  have h := onCells_correct _ (quadraticPart_low f) (cover A) (fun c hc => ((cs.1 c hc).2.2.2).trans hr)
  have he := funext (quadraticPart_eval f hd)
  simpa only [byCover,CubicOrthantReduction.solve,he,← cs.2] using h

def solve : {n : ℕ} → Objective n → HPoly n → Answer (Point n)
  | 3,f,A => if A=orthant 3 then inThree (quadraticPart f) else byCover f A
  | _,f,A => byCover f A

theorem solve_correct {n : ℕ} (f : Objective n) (hd : (asPolynomial f).totalDegree≤2)
    (A : HPoly n) (hr : rank A≤3) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve f A) := by
  match n with
  | 0 | 1 | 2 | _+4 => exact byCover_correct f hd A hr
  | 3 =>
    by_cases ha : A=orthant 3
    · subst A
      simp only [solve,if_true,orthant_spec,← funext (quadraticPart_eval f hd)]
      exact inThree_correct _ (quadraticPart_low f)
    · rw [solve,if_neg ha]; exact byCover_correct f hd A hr

theorem rank_three (A : HPoly 3) : rank A≤3 := by
  unfold rank
  simpa using (Submodule.finrank_le (Submodule.span ℝ (realRecession A)))

end TernaryQuadratic
