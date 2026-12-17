import CubicRationalBitChecks

namespace CubicBitThreshold
open CubicPolyhedra RationalProjection CubicRationalBitChecks CubicSignedGates CubicGateArithmetic
variable {n : ℕ}
structure RowCode (n : ℕ) where
  coeff : Fin n → Frac
  rhs : Frac
def negate (a : Frac) : Frac := ((a.1.2,a.1.1),a.2)
theorem negate_value (a : Frac) : rationalValue (negate a)= -rationalValue a := by
  simp only [rationalValue,negate,val,Int.cast_sub]; ring
theorem negate_good (a : Frac) (B : ℕ) (h : valid a ∧ bounded a B) :
    valid (negate a) ∧ bounded (negate a) B := by
  refine ⟨h.1,?_,h.2.2⟩
  change max a.1.2.length a.1.1.length≤B; rw [max_comm]; exact h.2.1
def inequality (r : RowCode n) : Inequality n := ⟨fun i => rationalValue (r.coeff i),rationalValue r.rhs⟩
def shifted (f : List (Term n)) (T : Frac) : List (Term n) := (negate T,.constant)::f
def terms (r : RowCode n) := shifted (List.ofFn fun i => (r.coeff i,Monomial.linear i)) r.rhs
theorem shift_value (f : List (Term n)) (T : Frac) (x : Point n) :
    evaluate (input (shifted f T)) x= -rationalValue T+evaluate (input f) x := by
  change rationalValue (negate T)*1+_= _; rw [negate_value,mul_one]; rfl
theorem row_value (r : RowCode n) (x : Point n) : evaluate (input (terms r)) x≤0 ↔
    dot (inequality r).coeff (rational x)≤(inequality r).rhs := by
  rw [terms,shift_value]
  simp only [input,evaluate,List.map_ofFn,List.sum_ofFn,Monomial.eval,dot,rational,inequality,Function.comp_apply]
  constructor <;> intro h <;> linarith

def queries (rs : List (RowCode n)) (f : List (Term n)) (T : Frac) := shifted f T::rs.map terms
def checkAll (x : Fin n → ZWord) : List (List (Term n)) → Count Bool
  | [] => (true,0)
  | f::fs => let a := test x f; let b := checkAll x fs; (a.1 && b.1,a.2+b.2+1)
def localBudget (m B : ℕ) := budget m B+14*words m B+6
theorem mono (m t B : ℕ) (h : m≤t) : localBudget m B≤localBudget t B := by
  have w := Nat.mul_le_mul_right (500*(B+1)) (Nat.succ_le_succ h)
  change words m B≤words t B at w
  have b := Nat.mul_le_mul h (Nat.mul_le_mul_left 1001000 (Nat.pow_le_pow_left (Nat.succ_le_succ w) 2))
  change budget m B≤budget t B at b
  unfold localBudget; omega
theorem all_spec (x : Fin n → ZWord) (fs : List (List (Term n))) (B M : ℕ) (hx : ∀ i,width (x i)≤B)
    (hs : ∀ f∈fs,f.length≤M ∧ ∀ t∈f,valid t.1 ∧ bounded t.1 B) :
    ((checkAll x fs).1=true ↔ ∀ f∈fs,evaluate (input f) (point x)≤0) ∧
    (checkAll x fs).2≤fs.length*localBudget M B := by
  induction fs with
  | nil => simp [checkAll]
  | cons f fs ih =>
    obtain ⟨sz,hf⟩ := hs _ List.mem_cons_self
    obtain ⟨a,b⟩ := test_spec x f B hx hf
    obtain ⟨c,d⟩ := ih (fun u hu => hs _ (List.mem_cons_of_mem _ hu))
    have e : (test x f).2+1≤localBudget M B := (show (test x f).2+1≤localBudget f.length B by unfold localBudget; omega).trans (mono _ _ _ sz)
    simp only [checkAll,Bool.and_eq_true,List.forall_mem_cons,a,c,iff_self,true_and,List.length_cons,add_mul,one_mul]; omega
def ready (r : RowCode n) (B : ℕ) := (valid r.rhs ∧ bounded r.rhs B) ∧ ∀ i,valid (r.coeff i) ∧ bounded (r.coeff i) B
theorem row_good (r : RowCode n) (B : ℕ) (h : ready r B) :
    ∀ t∈terms r,valid t.1 ∧ bounded t.1 B := by
  intro t ht; rcases List.mem_cons.mp ht with e|e
  · subst t; exact negate_good _ _ h.1
  · obtain ⟨i,he⟩ := List.mem_ofFn.mp e; exact he ▸ h.2 i
def verifier (x : Fin n → ZWord) (rs : List (RowCode n)) (f : List (Term n)) (T : Frac) := checkAll x (queries rs f T)
theorem threshold (x : Fin n → ZWord) (rs : List (RowCode n)) (f : List (Term n)) (T : Frac) (B : ℕ)
    (hx : ∀ i,width (x i)≤B) (hr : ∀ r∈rs,ready r B) (hf : ∀ t∈f,valid t.1 ∧ bounded t.1 B) (ht : valid T ∧ bounded T B) :
    ((verifier x rs f T).1=true ↔ inPoly (rs.map inequality) (rational (point x)) ∧ evaluate (input f) (point x)≤rationalValue T) ∧
    (verifier x rs f T).2≤(rs.length+1)*localBudget (max (f.length+1) (n+1)) B := by
  let M := max (f.length+1) (n+1)
  have common := all_spec x (queries rs f T) B M hx (by
    intro g hg; rcases List.mem_cons.mp hg with e|e
    · subst g; refine ⟨Nat.le_max_left ..,?_⟩
      intro t ht'; rcases List.mem_cons.mp ht' with eq|eq
      · subst t; exact negate_good _ _ ht
      · exact hf _ eq
    · obtain ⟨r,mem,rfl⟩ := List.mem_map.mp e
      exact ⟨by simpa only [terms,shifted,List.length_cons,List.length_ofFn] using (Nat.le_max_right (f.length+1) (n+1)),row_good r B (hr _ mem)⟩)
  refine ⟨common.1.trans ?_,by simpa only [queries,List.length_cons,List.length_map] using common.2⟩
  simp only [queries,List.forall_mem_cons,List.forall_mem_map,shift_value,row_value,inPoly]
  constructor
  · rintro ⟨h,hr'⟩; exact ⟨hr',by linarith⟩
  · rintro ⟨hr',h⟩; exact ⟨by linarith,hr'⟩
end CubicBitThreshold

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicBitThreshold.negate_value,
    `CubicBitThreshold.negate_good,
    `CubicBitThreshold.shift_value,
    `CubicBitThreshold.row_value,
    `CubicBitThreshold.mono,
    `CubicBitThreshold.all_spec,
    `CubicBitThreshold.row_good,
    `CubicBitThreshold.threshold]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
