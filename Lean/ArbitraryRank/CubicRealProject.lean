import CubicRealClauses
import CubicRealLine

/-! The variable at none is to be eliminated. After polynomial
specialization a conjunction is exactly a list of univariate tests.
Eliminate each disjunct separately. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
open Polynomial
variable {Γ : Type}

def put (y : Env Γ) (x : ℝ) : Env (Option Γ)
  | none => x
  | some i => y i

def polyVar (i : Option Γ) (y : Env Γ) : ℝ[X] :=
  match i with
  | none => X
  | some j => C (y j)

def varSeries (i : Option Γ) : Series (polyVar i) := by
  cases i with
  | none => exact Series.variableX
  | some j => exact Series.const (Code.var j)

def substitute (y : Env Γ) : Poly (Option Γ) →+* ℝ[X] :=
  MvPolynomial.eval₂Hom (C.comp (base.subtype : Coeff →+* ℝ)) (fun i => polyVar i y)

theorem expand (y : Env Γ) (p : Poly (Option Γ)) :
    substitute y p = ∑ d ∈ p.support, C (p.coeff d : ℝ) *
      ∏ i ∈ d.support, (polyVar i y) ^ (d i) := by
  exact MvPolynomial.eval₂_eq (C.comp (base.subtype : Coeff →+* ℝ)) (fun i => polyVar i y) p

def coefficients (p : Poly (Option Γ)) : Series fun y => substitute y p := by
  refine (Series.sum p.support fun d =>
    (Series.const (Code.lit (p.coeff d) (p.coeff d).property)).mul
      (Series.prod d.support fun i => (varSeries i).pow (d i))).congr fun y => ?_
  exact (expand y p).symm

theorem eval_substitute (y : Env Γ) (x : ℝ) (p : Poly (Option Γ)) :
    (substitute y p).eval x = read (put y x) p := by
  suffices h : (evalRingHom x).comp (substitute y) = read (put y x) from DFunLike.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [substitute]
    rfl
  · intro i
    cases i <;> simp [substitute,polyVar,put]

def restrict (a : Atom (Option Γ)) : Condition Γ := ⟨a.1,_,coefficients a.2⟩

theorem restrict_spec (l : Clause (Option Γ)) (y : Env Γ) (x : ℝ) :
    passes (l.map restrict) y x ↔ matchesAll l (put y x) := by
  constructor
  · intro h a ha
    rw [← eval_substitute]
    exact h (restrict a) (List.mem_map_of_mem ha)
  · intro h c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    have he := h a ha
    rw [← eval_substitute] at he
    exact he

def project {p : Env (Option Γ) → Prop} (a : Test p) :
    Test fun y => ∃ x, p (put y x) := by
  refine Test.congr (Test.anyList (fun l => line (l.map restrict)) (clauses a)) fun y => ?_
  constructor
  · rintro ⟨l,hl,x,h⟩
    exact ⟨x,(clauses_spec a _).mp ⟨l,hl,(restrict_spec ..).mp h⟩⟩
  · rintro ⟨x,h⟩
    obtain ⟨l,hl,hl'⟩ := (clauses_spec a _).mpr h
    exact ⟨l,hl,x,(restrict_spec ..).mpr hl'⟩

def allAt {p : Env (Option Γ) → Prop} (a : Test p) :
    Test fun y => ∀ x, p (put y x) :=
  Test.congr (Test.neg (project (Test.neg a))) fun _ => by simp

#print axioms project
end CubicMin.RealQE
