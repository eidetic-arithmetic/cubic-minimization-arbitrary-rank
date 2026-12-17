import CubicMonotoneTails

namespace CubicTailComplexity
open CubicMonotoneTails CubicRawBitInput CubicBitThreshold CubicPolyhedra IntegerLineOptimizer RationalProjection
variable {p r : ℕ}
def feasible (A : List (Inequality n)) (x : Point n) := A.all fun h => decide (dot h.coeff (rational x)≤h.rhs)
def candidates (p r U : ℕ) (A : List (Inequality (p+r))) := ((positions p U).map (pt (r:=r))).filter (feasible A)
theorem candidates_spec (U : ℕ) (A : List (Inequality (p+r))) (x : Point (p+r)) :
    x∈candidates p r U A ↔ (∃ a : Pos p U,pt a=x) ∧ inPoly A (rational x) := by
  simp only [candidates,List.mem_filter,List.mem_map,complete,true_and,feasible,List.all_eq_true,decide_eq_true_eq,inPoly]

def minList (F : X → ℚ) : List X → Answer X
  | [] => .empty | x::xs => .minimum (TernaryCoercive.scan F xs x)
theorem min_list (F : X → ℚ) (xs : List X) : Correct F (fun x => x∈xs) (minList F xs) := by
  cases xs with
  | nil => simp [Correct,minList]
  | cons x xs =>
    have ⟨mem,le,rest⟩ := TernaryCoercive.scan_spec F xs x
    exact ⟨List.mem_cons.mpr mem,fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ le) (rest y)⟩

def solve (f : Objective (p+r)) (A : List (Inequality (p+r))) (U : ℕ) := minList (evaluate f) (candidates p r U A)
theorem minimum (f : Objective (p+r)) (A : List (Inequality (p+r))) (U : ℕ)
    (hf : positiveTail (p:=p) f) (hr : positiveRows (p:=p) A) :
    Correct (evaluate f) (fun x => inPoly (orig p r U A) (rational x)) (solve f A U) := by
  apply BinaryQuadraticMinimum.dominated (min_list _ _)
  · intro x hx; obtain ⟨⟨a,rfl⟩,hp⟩ := (candidates_spec U A x).1 hx
    exact List.forall_mem_append.mpr ⟨pt_box U a,hp⟩
  · intro x hx; obtain ⟨a,hh,he⟩ := retract f A U hf hr x hx
    exact ⟨pt a,(candidates_spec U A _).2 ⟨⟨a,rfl⟩,hh⟩,he⟩

def anyBits (check : X → Bool × ℕ) : List X → Bool × ℕ
  | [] => (false,0)
  | a::as => let z := check a; let t := anyBits check as; (z.1 || t.1,z.2+t.2+1)
theorem any_spec (check : X → Bool × ℕ) (xs : List X) (K : ℕ) (hc : ∀ x∈xs,(check x).2≤K) :
    ((anyBits check xs).1=true ↔ ∃ x∈xs,(check x).1=true) ∧ (anyBits check xs).2≤xs.length*(K+1) := by
  induction xs with
  | nil => simp [anyBits]
  | cons a as ih =>
    obtain ⟨e,c⟩ := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))
    have t := hc a List.mem_cons_self
    simp only [anyBits,Bool.or_eq_true,List.exists_mem_cons_iff,e,iff_self,true_and,List.length_cons,add_mul,one_mul]
    calc
      _ ≤ K+(as.length*(K+1))+1 := Nat.add_le_add_right (Nat.add_le_add t c) _
      _ = _ := by ac_rfl

def threshold (f : Objective (p+r)) (A : List (Inequality (p+r))) (U B : ℕ) (T : ℚ) :=
  anyBits (fun a => CubicRawBitInput.run f A (pt a) T B) (positions p U)
theorem threshold_cost (f : Objective (p+r)) (A : List (Inequality (p+r))) (U B : ℕ) (T : ℚ)
    (hc : positiveTail (p:=p) f) (hr : positiveRows (p:=p) A)
    (hf : ∀ t∈f,fits B t.1) (hA : ∀ h∈A,rowFits B h) (hT : fits B T) (hU : U<2^B) :
    ((threshold (p:=p) f A U B T).1=true ↔ ∃ x,inPoly (orig p r U A) (rational x) ∧ evaluate f x≤T) ∧
    (threshold (p:=p) f A U B T).2≤(U+1)^p*((A.length+1)*localBudget (max (f.length+1) (p+r+1)) B+1) := by
  have localTest (a : Pos p U) := ordinary_witness f A (pt a) T B hf hA (by
    intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [pt,Fin.append_left,Int.natAbs_natCast] using (Nat.le_of_lt_succ (a j).isLt).trans_lt hU
    · simp only [pt,Fin.append_right,Pi.zero_apply,Int.natAbs_zero]; positivity) hT
  have ⟨eq,cost⟩ := any_spec (fun a : Pos p U => CubicRawBitInput.run f A (pt a) T B) (positions p U) _ (fun a _ => (localTest a).2)
  refine ⟨eq.trans ?_,by simpa only [positions,List.length_ofFn] using cost⟩
  constructor
  · rintro ⟨a,_,yes⟩; obtain ⟨h,v⟩ := (localTest a).1.mp yes
    exact ⟨pt a,List.forall_mem_append.mpr ⟨pt_box U a,h⟩,v⟩
  · rintro ⟨x,h,v⟩; obtain ⟨a,h',v'⟩ := retract f A U hc hr x h
    exact ⟨a,complete U a,(localTest a).1.mpr ⟨h',v'.trans v⟩⟩
end CubicTailComplexity

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicTailComplexity.candidates_spec,
    `CubicTailComplexity.min_list,
    `CubicTailComplexity.minimum,
    `CubicTailComplexity.any_spec,
    `CubicTailComplexity.threshold_cost]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
