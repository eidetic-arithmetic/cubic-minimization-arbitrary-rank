import CubicBitThreshold

namespace CubicRawBitInput
open CubicPolyhedra RationalProjection CubicBitThreshold CubicRationalBitChecks CubicSignedGates
variable {n : ℕ}
def fits (B : ℕ) (q : ℚ) := q.num.natAbs<2^B ∧ q.den<2^B
def field (B : ℕ) (q : ℚ) : Frac := (encode B q.num,encode B (q.den:ℤ))
theorem field_spec (B : ℕ) (q : ℚ) (h : fits B q) :
    rationalValue (field B q)=q ∧ valid (field B q) ∧ bounded (field B q) B := by
  have num := encode_spec B q.num h.1
  have den := encode_spec B (q.den:ℤ) (by simpa using h.2)
  change (val (encode B q.num):ℚ)/(val (encode B (q.den:ℤ)):ℚ)=q ∧ 0<val (encode B (q.den:ℤ)) ∧ _; rw [num.1,den.1]
  exact ⟨by simpa using Rat.num_div_den q,by exact_mod_cast q.den_pos,num.2.le,den.2.le⟩
def polynomial (B : ℕ) (f : Objective n) : List (Term n) := f.map (fun t => (field B t.1,t.2))
def row (B : ℕ) (r : Inequality n) : RowCode n := ⟨fun i => field B (r.coeff i),field B r.rhs⟩
theorem polynomial_spec (f : Objective n) (B : ℕ) (hf : ∀ t∈f,fits B t.1) : input (polynomial B f)=f := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    change (rationalValue (field B t.1),t.2)::input (polynomial B ts)=t::ts
    rw [(field_spec _ _ (hf _ List.mem_cons_self)).1,ih (fun a ha => hf _ (List.mem_cons_of_mem _ ha))]
def rowFits (B : ℕ) (r : Inequality n) := fits B r.rhs ∧ ∀ i,fits B (r.coeff i)
theorem row_spec (B : ℕ) (r : Inequality n) (h : rowFits B r) : inequality (row B r)=r ∧ ready (row B r) B := by
  obtain ⟨p,b⟩ := field_spec B r.rhs h.1
  have num (i) := field_spec B (r.coeff i) (h.2 i)
  refine ⟨?_,b,fun i => (num i).2⟩
  cases r with
  | mk c rhs =>
    change Inequality.mk (fun i => rationalValue (field B (c i))) (rationalValue (field B rhs))=_
    rw [p,show (fun i => rationalValue (field B (c i)))=c from funext fun i => (num i).1]
def run (f : Objective n) (A : List (Inequality n)) (x : Point n) (T : ℚ) (B : ℕ) :=
  verifier (fun i => encode B (x i)) (A.map (row B)) (polynomial B f) (field B T)
theorem ordinary_witness (f : Objective n) (A : List (Inequality n)) (x : Point n) (T : ℚ) (B : ℕ)
    (hf : ∀ t∈f,fits B t.1) (hA : ∀ r∈A,rowFits B r) (hx : ∀ i,(x i).natAbs<2^B) (ht : fits B T) :
    ((run f A x T B).1=true ↔ inPoly A (rational x) ∧ evaluate f x≤T) ∧
    (run f A x T B).2≤(A.length+1)*localBudget (max (f.length+1) (n+1)) B := by
  let z := fun i => encode B (x i)
  have pointEq : point z=x := funext (fun i => (encode_spec _ _ (hx i)).1)
  have rows : (A.map (row B)).map inequality=A := by
    induction A with
    | nil => rfl
    | cons r rs ih =>
      change inequality (row B r)::(rs.map (row B)).map inequality=r::rs
      rw [(row_spec _ _ (hA _ List.mem_cons_self)).1,ih (fun s hs => hA _ (List.mem_cons_of_mem _ hs))]
  have pass := threshold z (A.map (row B)) (polynomial B f) (field B T) B
    (fun i => (encode_spec _ _ (hx i)).2.le)
    (by intro r hr; obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hr; exact (row_spec _ _ (hA _ mem)).2)
    (by intro t h; obtain ⟨s,mem,rfl⟩ := List.mem_map.mp h; exact (field_spec _ _ (hf _ mem)).2)
    (field_spec _ _ ht).2
  rw [polynomial_spec _ B hf] at pass
  simpa only [run,pointEq,rows,(field_spec _ _ ht).1,polynomial_spec _ B hf,polynomial,List.length_map] using pass
end CubicRawBitInput

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicRawBitInput.field_spec,
    `CubicRawBitInput.polynomial_spec,
    `CubicRawBitInput.row_spec,
    `CubicRawBitInput.ordinary_witness]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
