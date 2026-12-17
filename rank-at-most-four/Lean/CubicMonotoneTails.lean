import CubicRawBitInput
import CubicBeyondThree

namespace CubicMonotoneTails
open CubicPolyhedra CubicOrthantReduction IntegerLineOptimizer OneRecessionDirection
open TernarySlices RationalProjection CubicRawBitInput CubicBitThreshold
variable {p r : ℕ}
abbrev Pos (p U : ℕ) := Fin p → Fin (U+1)
def box (p r U : ℕ) : HPoly (p+r) :=
  orthant (p+r) ++ (List.finRange p).map fun i => ⟨axis (i.castAdd r),(U:ℚ)⟩
theorem box_spec (U : ℕ) (x : Point (p+r)) :
    inPoly (box p r U) (rational x) ↔ nonneg x ∧ ∀ i : Fin p,x (i.castAdd r)≤(U:ℤ) := by
  simp only [box,inPoly,List.forall_mem_append,List.forall_mem_map,List.mem_finRange,forall_true_left,axis_eval,rational]
  constructor
  · rintro ⟨a,b⟩; exact ⟨(orthant_spec ..).1 a,fun i => by exact_mod_cast b i⟩
  · rintro ⟨a,b⟩; exact ⟨(orthant_spec ..).2 a,fun i => by exact_mod_cast b i⟩
def orig (p r U : ℕ) (A : HPoly (p+r)) := box p r U++A
def pt (a : Pos p U) : Point (p+r) := Fin.append (fun i => ((a i : ℕ):ℤ)) (0 : Point r)
def baseOnly : Monomial (p+r) → Prop
  | .constant => True | .linear i => i.val<p | .quadratic i j => i.val<p ∧ j.val<p
  | .cubic i j k => i.val<p ∧ j.val<p ∧ k.val<p
def positiveTail (f : Objective (p+r)) := ∀ t∈f,baseOnly (p:=p) (r:=r) t.2 ∨ 0≤t.1
def positiveRows (A : HPoly (p+r)) := ∀ h∈A,∀ j : Fin r,0≤h.coeff (Fin.natAdd p j)
private theorem same {x z : Point (p+r)} (h : ∀ i : Fin p,x (i.castAdd r)=z (i.castAdd r))
    (i : Fin (p+r)) (hi : i.val<p) : x i=z i := h ⟨i.val,hi⟩
private theorem monomial_le {n : ℕ} (m : Monomial n) {x z : Point n} (hx : nonneg x)
    (h : ∀ i,x i≤z i) : m.eval x ≤ m.eval z := by
  have b (i) : (x i:ℚ)≤z i := by exact_mod_cast h i
  have nn (i) : (0:ℚ)≤x i := by exact_mod_cast hx i
  have top (i) := (nn i).trans (b i)
  have prod (i j) := mul_le_mul (b i) (b j) (nn j) (top i)
  cases m with
  | constant => exact le_rfl
  | linear i => exact b i
  | quadratic i j => exact prod i j
  | cubic i j k => exact mul_le_mul (prod i j) (b k) (nn k) (mul_nonneg (top i) (top j))
private theorem mono_value (f : Objective (p+r)) (hf : positiveTail (p:=p) f) {x z : Point (p+r)}
    (hx : nonneg x) (h : ∀ i,x i≤z i) (eq : ∀ i : Fin p,x (i.castAdd r)=z (i.castAdd r)) : evaluate f x≤evaluate f z := by
  induction f with
  | nil => exact le_rfl
  | cons t ts ih =>
    refine add_le_add ?_ (ih (fun a ha => hf _ (List.mem_cons_of_mem _ ha)))
    rcases hf t List.mem_cons_self with b|nn
    · have e : t.2.eval x=t.2.eval z := by
        cases em : t.2 with
        | constant => rfl
        | linear i => rw [em] at b; simp only [Monomial.eval,same eq i b]
        | quadratic i j => rw [em] at b; simp only [Monomial.eval,same eq i b.1,same eq j b.2]
        | cubic i j k => rw [em] at b; simp only [Monomial.eval,same eq i b.1,same eq j b.2.1,same eq k b.2.2]
      exact le_of_eq (congrArg (t.1*·) e)
    · exact mul_le_mul_of_nonneg_left (monomial_le _ hx h) nn

theorem retract (f : Objective (p+r)) (A : HPoly (p+r)) (U : ℕ) (hf : positiveTail (p:=p) f)
    (hA : positiveRows (p:=p) A) (x : Point (p+r)) (hx : inPoly (orig p r U A) (rational x)) :
    ∃ a : Pos p U,inPoly A (rational (pt a)) ∧ evaluate f (pt a)≤evaluate f x := by
  obtain ⟨bh,ah⟩ := List.forall_mem_append.mp hx
  obtain ⟨nn,bd⟩ := (box_spec U x).mp bh
  let a : Pos p U := fun i => ⟨(x (i.castAdd r)).toNat,by have := bd i; omega⟩
  have eq (i : Fin p) : (pt a : Point (p+r)) (i.castAdd r)=x (i.castAdd r) := by simp [pt,a,Int.toNat_of_nonneg (nn _)]
  have good (i : Fin (p+r)) : 0≤pt a i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [pt]
  have mon (i : Fin (p+r)) : pt a i≤x i := by
    refine Fin.addCases (fun j => (eq j).le) (fun j => ?_) i; simpa [pt] using nn (Fin.natAdd p j)
  refine ⟨a,?_,mono_value _ hf good mon eq⟩
  intro h hh; refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) (ah h hh)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [rational,eq,le_refl]
  · apply mul_le_mul_of_nonneg_left _ (hA _ hh j); change ((pt a (Fin.natAdd p j):ℤ):ℚ)≤(x (Fin.natAdd p j):ℚ); exact_mod_cast mon (Fin.natAdd p j)

theorem pt_box (U : ℕ) (a : Pos p U) : inPoly (box p r U) (rational (pt a)) := by
  apply (box_spec ..).2; constructor
  · intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [pt]
  · intro i; simpa [pt] using (show (((a i):ℕ):ℤ)≤(U:ℤ) by exact_mod_cast (Nat.le_of_lt_succ (a i).isLt))
def positions (p U : ℕ) : List (Pos p U) := List.ofFn (fun i : Fin ((U+1)^p) => finFunctionFinEquiv.symm i)
theorem complete (U : ℕ) (a : Pos p U) : a∈positions p U := List.mem_ofFn.mpr ⟨finFunctionFinEquiv a,finFunctionFinEquiv.symm_apply_apply a⟩
end CubicMonotoneTails

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicMonotoneTails.box_spec,
    `CubicMonotoneTails.retract,
    `CubicMonotoneTails.pt_box,
    `CubicMonotoneTails.complete]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
