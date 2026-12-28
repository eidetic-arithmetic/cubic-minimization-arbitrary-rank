import Squares.Records
import Squares.Slices
import Squares.Epi

/-!
Identify all mixed coefficients. The matrix of a term v_i v_j is the
sum of the two ordered products, including when the indices coincide.
-/
noncomputable section
namespace Squares.One.Cubic
variable {I : Type}

def unit (a : ℤ) (i : I) : Price (I → ℚ) :=
  (a : ℚ) • (LinearMap.proj i)

def both (a : ℤ) (i j : I) : Form (I → ℚ) :=
  (unit a i).smulRight (unit 1 j) + (unit a j).smulRight (unit 1 i)

theorem mixed (a : ℤ) (i j : I) : Form.Sym (both a i j) := by
  intro v w
  simp [both,unit]
  ring

theorem single (a : ℤ) (r s : ℕ) (h : r+s ≤ 2) (i : I) :
    Records (fun x t v => a*x^r*t^s*v i) := by
  have e : (r = 0 ∧ s = 0) ∨ (r = 1 ∧ s = 0) ∨ (r = 2 ∧ s = 0) ∨
      (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 1) ∨ (r = 0 ∧ s = 2) := by omega
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  case' inl => refine ⟨{blank I with r₀ := unit a i},0,?_⟩
  case' inr.inl => refine ⟨{blank I with r₁ := unit a i},0,?_⟩
  case' inr.inr.inl => refine ⟨{blank I with r₂ := unit a i},0,?_⟩
  case' inr.inr.inr.inl => refine ⟨{blank I with l₀ := unit a i},0,?_⟩
  case' inr.inr.inr.inr.inl => refine ⟨{blank I with l₁ := unit a i},0,?_⟩
  case' inr.inr.inr.inr.inr => refine ⟨blank I,unit a i,?_⟩
  all_goals
    intro x t v
    simp [Pencil.raw_eq,blank,Pencil.b,Pencil.l,Pencil.r,Pencil.base,unit,castGrid]
  all_goals ring

theorem double (a : ℤ) (r s : ℕ) (h : r+s ≤ 1) (i j : I) :
    Records (fun x t v => a*x^r*t^s*v i*v j) := by
  have e : (r = 0 ∧ s = 0) ∨ (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1) := by omega
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  case' inl => refine ⟨{blank I with B := both a i j, sb := mixed a i j},0,?_⟩
  case' inr.inl => refine ⟨{blank I with D := both a i j, sd := mixed a i j},0,?_⟩
  case' inr.inr => refine ⟨{blank I with A := both a i j, sa := mixed a i j},0,?_⟩
  all_goals
    intro x t v
    simp [Pencil.raw_eq,blank,Pencil.b,Pencil.l,Pencil.r,Pencil.base,both,unit,castGrid]
    ring

variable {f : Objective I}

theorem Core.records (h : Core f) : Records f := by
  induction h with
  | scalar a r s h => exact Cubic.scalar a r s h
  | single a r s h i => exact Cubic.single a r s h i
  | double a r s h i j => exact Cubic.double a r s h i j
  | add _ _ ih ik => exact ih.add ik

open Polynomial
variable [Fintype I]

theorem Core.grid (h : Core f) :
    ∃ (P : Data I) (d : Price (I → ℚ)), P.Grid (sheet h) d 0 := by
  obtain ⟨P,d,g⟩ := h.records
  refine ⟨P,d,fun x t v => ?_⟩
  simp only [smul_zero,zero_add,g,sheet,Int.cast_mul,Int.cast_ofNat]

theorem Core.regular (h : Core f) {s : ℤ[X]} (hs : Tall s) :
    (sheet h).Regular (Sheet.epi s) := by
  obtain ⟨P,d,g⟩ := h.grid
  exact g.regular hs

end Squares.One.Cubic
