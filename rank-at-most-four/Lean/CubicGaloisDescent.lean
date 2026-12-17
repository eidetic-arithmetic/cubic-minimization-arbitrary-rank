import CubicSingularJoins
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Trace.Basic

namespace CubicGaloisDescent
open CubicPolyhedra CubicSingularJoins
variable {n : ℕ} {K : Type*} [Field K] [CharZero K]
private theorem scale_polar (f : Objective n) (u v : Vec n K) (c : K) :
    polar f castQ (c • u) v=c^2*polar f castQ u v := by
  unfold polar; induction f with
  | nil => simp [tri]
  | cons p ps ih =>
    have cons (x y z : Vec n K) : tri (p::ps) castQ x y z=(p.1:K)*atom x y z p.2+tri ps castQ x y z := rfl
    simp only [cons]; cases e : p.2 <;> simp [atom,Pi.smul_apply,smul_eq_mul] <;> linear_combination ih
theorem maximal_locus (f : Objective n) (U : Submodule K (Vec n K))
    (hu : ∀ x∈U,singular f x) (hir : Irreducible (leading f : Poly n K))
    (large : n≤Module.finrank K U+2) (x : Vec n K) : singular f x ↔ x∈U := by
  refine ⟨fun hx => ?_,fun h => hu x h⟩
  let V : Submodule K (Vec n K) := Submodule.span K {x}
  have hv (y) (hy : y∈V) : singular f y := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    intro v; rw [scale_polar,hx v,mul_zero]
  have d := codimension f U V hu hv hir
  have eq : U=U⊔V := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  exact eq ▸ (le_sup_right (a:=U) (b:=V) (Submodule.subset_span (Set.mem_singleton x)))
def act (σ : K ≃ₐ[ℚ] K) (x : Vec n K) : Vec n K := fun i => σ (x i)
private theorem act_tri (σ : K ≃ₐ[ℚ] K) (f : Objective n) (x y z : Vec n K) :
    tri f castQ (act σ x) (act σ y) (act σ z)=σ (tri f castQ x y z) := by
  induction f with
  | nil => simp [tri]
  | cons p ps ih =>
    have cons (u v w : Vec n K) : tri (p::ps) castQ u v w=(p.1:K)*atom u v w p.2+tri ps castQ u v w := rfl
    simp only [cons,ih,map_add,map_mul,map_ratCast]; cases e : p.2 <;> simp [atom,act]
theorem conjugate (σ : K ≃ₐ[ℚ] K) (f : Objective n) (x : Vec n K) (h : singular f x) :
    singular f (act σ x) := by
  intro v
  let w := act σ.symm v
  have e : v=act σ w := by ext i; simp [w,act]
  rw [e]; simp only [polar,act_tri,←map_add]
  change σ (polar f castQ x w)=0; rw [h w,map_zero]

def rationalPoints (U : Submodule K (Vec n K)) : Set (Vec n K) :=
  {v | v∈U ∧ ∃ q : Vec n ℚ,v=fun j => (q j:K)}
theorem rational_span [FiniteDimensional ℚ K] [IsGalois ℚ K] (U : Submodule K (Vec n K))
    (stable : ∀ (σ : K ≃ₐ[ℚ] K) x,x∈U → act σ x∈U) :
    Submodule.span K (rationalPoints U)=U := by
  classical
  apply le_antisymm (Submodule.span_le.mpr (fun _ hx => hx.1))
  intro x hx
  let b := Module.finBasis ℚ K
  let d := (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) b
  let row (i) : Vec n ℚ := fun j => Algebra.trace ℚ K (x j*b i)
  let z (i) : Vec n K := fun j => (row i j:K)
  have inz (i) : z i∈U := by
    have expr : z i=∑ σ : K ≃ₐ[ℚ] K,act σ (b i • x) := by
      ext j
      change algebraMap ℚ K (Algebra.trace ℚ K (x j*b i))=_
      rw [trace_eq_sum_automorphisms]
      simp [Finset.sum_apply,act,mul_comm]
    rw [expr]
    exact U.sum_mem (fun σ _ => stable _ _ (U.smul_mem (b i) hx))
  have recover : (∑ i,d i • z i)=x := by
    ext j
    have h := d.sum_repr (x j)
    simpa [d,z,row,Finset.sum_apply,Algebra.traceForm_apply,Algebra.smul_def,mul_comm] using h
  rw [←recover]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨inz i,row i,rfl⟩)
theorem singular_span [FiniteDimensional ℚ K] [IsGalois ℚ K] (f : Objective n)
    (U : Submodule K (Vec n K)) (hu : ∀ x∈U,singular f x) (hir : Irreducible (leading f : Poly n K))
    (large : n≤Module.finrank K U+2) : Submodule.span K (rationalPoints U)=U := by
  apply rational_span; intro σ x hx
  exact (maximal_locus f U hu hir large _).1 (conjugate σ f x (hu x hx))
end CubicGaloisDescent

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicGaloisDescent.maximal_locus,
    `CubicGaloisDescent.conjugate,
    `CubicGaloisDescent.rational_span,
    `CubicGaloisDescent.singular_span]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
