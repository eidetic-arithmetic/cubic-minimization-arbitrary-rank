import Squares.Model
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
Independent lattice coordinates and the decomposition of a genuine
multivariate cubic into a quadratic in the free block and a homogeneous cube.
-/
noncomputable section
namespace Squares.One.Cubic
open MvPolynomial

inductive Var (I : Type) where
  | x
  | t
  | free (i : I)
  deriving DecidableEq, Fintype

variable {I : Type}
abbrev Objective (I : Type) := ℤ → ℤ → (I → ℤ) → ℤ

def join {R : Type} (x t : R) (v : I → R) : Var I → R
  | .x => x
  | .t => t
  | .free i => v i

def read (f : MvPolynomial (Var I) ℤ) : Objective I :=
  fun x t v => eval (join x t v) f

inductive Core : Objective I → Prop where
  | scalar (a : ℤ) (r s : ℕ) (h : r+s ≤ 3) : Core (fun x t _ => a*x^r*t^s)
  | single (a : ℤ) (r s : ℕ) (h : r+s ≤ 2) (i : I) :
      Core (fun x t v => a*x^r*t^s*v i)
  | double (a : ℤ) (r s : ℕ) (h : r+s ≤ 1) (i j : I) :
      Core (fun x t v => a*x^r*t^s*v i*v j)
  | add {f g : Objective I} (hf : Core f) (hg : Core g) : Core (fun x t v => f x t v + g x t v)

def Split (f : Objective I) : Prop :=
  ∃ (g : Objective I) (u : (I → ℤ) → ℤ), Core g ∧
    (∀ k : ℤ, ∀ v, u (k • v) = k^3 * u v) ∧
    ∀ x t v, f x t v = g x t v + u v

theorem core_zero : Core (fun _ _ (_ : I → ℤ) => 0) := by
  simpa using Core.scalar (I := I) 0 0 0 (by decide)

theorem Core.split {f : Objective I} (h : Core f) : Split f :=
  ⟨f,fun _ => 0,h,by simp,by simp⟩

theorem Split.add {f g : Objective I} (h : Split f) (k : Split g) :
    Split (fun x t v => f x t v + g x t v) := by
  obtain ⟨a,u,ha,hu,he⟩ := h
  obtain ⟨b,v,hb,hv,hf⟩ := k
  refine ⟨_,fun w => u w + v w,ha.add hb,?_,?_⟩
  · intro n w
    simp only [hu,hv,mul_add]
  · intro x t w
    simp only [he,hf]
    ring

theorem atom (a : ℤ) (r s : ℕ) (L : List I) (h : r+s+L.length ≤ 3) :
    Split (fun x t v => a*x^r*t^s*(L.map v).prod) := by
  match L with
  | [] =>
    simp only [List.map_nil,List.prod_nil,mul_one]
    exact (Core.scalar a r s (by simp_all)).split
  | [i] =>
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact (Core.single a r s (by simp at h; omega) i).split
  | [i,j] =>
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    exact (Core.double a r s (by simp at h; omega) i j).split
  | i::j::k::ls =>
    simp only [List.length_cons] at h
    have hr : r = 0 := by omega
    have hs : s = 0 := by omega
    have hl : ls = [] := List.length_eq_zero_iff.mp (by omega)
    subst r s ls
    refine ⟨_,fun v => a*v i*v j*v k,core_zero,?_,?_⟩
    · intro n v
      simp only [Pi.smul_apply]
      change a*(n*v i)*(n*v j)*(n*v k) = _
      ring
    · intro x t v
      simp
      ring

def Word (p : MvPolynomial (Var I) ℤ) :=
  ∃ (a : ℤ) (r s : ℕ) (L : List I), r+s+L.length ≤ p.totalDegree ∧
    ∀ x t v, read p x t v = a*x^r*t^s*(L.map v).prod

theorem word (u : Var I →₀ ℕ) (a : ℤ) : Word (monomial u a) := by
  apply induction_on_monomial (motive := Word)
  · intro b
    exact ⟨b,0,0,[],by simp,by simp [read]⟩
  intro p i hp
  by_cases hz : p = 0
  · subst p
    exact ⟨0,0,0,[],by simp,by simp [read]⟩
  obtain ⟨c,r,s,L,hd,he⟩ := hp
  have deg : (p*X i).totalDegree = p.totalDegree + 1 := by
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero i),totalDegree_X]
  cases i with
  | x =>
    refine ⟨c,r+1,s,L,by omega,fun x t v => ?_⟩
    simp only [read,eval_mul,eval_X,join,pow_succ] at he ⊢
    rw [he]
    ring
  | t =>
    refine ⟨c,r,s+1,L,by omega,fun x t v => ?_⟩
    simp only [read,eval_mul,eval_X,join,pow_succ] at he ⊢
    rw [he]
    ring
  | free j =>
    refine ⟨c,r,s,j::L,by simp only [List.length_cons]; omega,fun x t v => ?_⟩
    simp only [read,eval_mul,eval_X,join,List.map_cons,List.prod_cons] at he ⊢
    rw [he]
    ring

theorem split (p : MvPolynomial (Var I) ℤ) (h : p.totalDegree ≤ 3) : Split (read p) := by
  classical
  have each (u) (hu : u ∈ p.support) : Split (read (monomial u (p.coeff u))) := by
    obtain ⟨a,r,s,L,hd,he⟩ := word u (p.coeff u)
    have low : (monomial u (p.coeff u)).totalDegree ≤ p.totalDegree :=
      (totalDegree_monomial_le _ _).trans (Finset.le_sup (f := fun v : Var I →₀ ℕ =>
        v.sum fun _ => id) hu)
    rw [show read (monomial u (p.coeff u)) = _ from
      funext (fun x => funext (fun t => funext (he x t)))]
    exact atom a r s L (hd.trans (low.trans h))
  have many (S : Finset (Var I →₀ ℕ)) (hs : S ⊆ p.support) :
      Split (read (∑ u ∈ S, monomial u (p.coeff u))) := by
    induction S using Finset.induction_on with
    | empty => unfold read; simpa using (core_zero (I := I)).split
    | @insert u S hu ih =>
      rw [Finset.sum_insert hu]
      have hy := (each u (hs (Finset.mem_insert_self _ _))).add
        (ih (fun v hv => hs (Finset.mem_insert_of_mem hv)))
      unfold read
      simpa only [read,eval_add] using hy
  simpa only [← p.as_sum] using many p.support (fun _ hv => hv)

theorem Core.line {f : Objective I} (h : Core f) (x t : ℤ) (v : I → ℤ) :
    ∃ a b c : ℤ, ∀ k : ℤ, f x t (k • v) = a*k^2 + b*k + c := by
  induction h with
  | scalar a r s _ => exact ⟨0,0,a*x^r*t^s,by simp⟩
  | single a r s _ i =>
    refine ⟨0,a*x^r*t^s*v i,0,fun k => ?_⟩
    change _ * (k*v i) = _
    ring
  | double a r s _ i j =>
    refine ⟨a*x^r*t^s*v i*v j,0,0,fun k => ?_⟩
    change _ * (k*v i) * (k*v j) = _
    ring
  | add _ _ ih ik =>
    obtain ⟨a,b,c,h⟩ := ih
    obtain ⟨d,e,g,k⟩ := ik
    exact ⟨a+d,b+e,c+g,fun n => by simp only [h,k]; ring⟩

end Squares.One.Cubic
