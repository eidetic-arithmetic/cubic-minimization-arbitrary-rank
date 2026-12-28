import Squares.OneSquare
import Squares.Cover
import Mathlib.Algebra.Polynomial.Roots

/-!
A fixed base point and a fixed abscissa are the degenerate charts.
Polynomial coordinates constant on the nonnegative integers are constant
on all integers, so forgetting fixed slots preserves path injectivity.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Set

theorem fixed_coord {p : ℤ[X]} {a : ℤ} (h : ∀ n ≥ 0, eval n p = a) :
    ∀ n, eval n p = a := by
  have he : p = C a := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ici_infinite (0 : ℤ)).mono
    intro n hn
    exact (h n hn).trans (eval_C.symm)
  simp [he]

namespace Sheet
variable {I : Type} [Fintype I] (F : Sheet I)

theorem regular_point (x t : ℤ) : F.Regular {(x,t)} := by
  obtain ⟨Q,hQ⟩ := F.slice (C x) (C t)
  have e (z : I → ℤ) : cost Q.H Q.b Q.d 0 z + eval 0 Q.c = F.val (x,t) z := by
    simpa only [Problem.val,eval_C] using hQ 0 z
  let ray := fun v : I → ℤ => fun i => X * C (v i)
  have ev (v : I → ℤ) (k : ℤ) : evalVec k (ray v) = k • v := by
    funext j
    simp [ray,evalVec]
  have no (he : ¬ F.Escapes {(x,t)}) : ¬Falls (cost Q.H Q.b Q.d 0) := by
    rintro ⟨v,hv⟩
    apply he
    refine ⟨C x,C t,ray v,by simp,fun m => ?_⟩
    filter_upwards [hv (m-eval 0 Q.c)] with n hn
    rw [eval_C,eval_C,ev,← e]
    omega
  constructor
  · intro he
    obtain ⟨u,hu⟩ := (fixed Q.symm Q.b Q.pos 0).resolve_left (no he)
    refine ⟨F.val (x,t) u,?_⟩
    rintro _ rfl v
    rw [← e,← e]
    exact add_le_add_left (hu v) _
  intro he hf m
  have nc : ¬ConstantLine (cost Q.H Q.b Q.d 0) := by
    rintro ⟨v,hv,h⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    change v i ≠ 0 at hi
    apply hf
    refine ⟨C x,C t,ray v,eval 0 Q.c,?_,?_⟩
    · intro a b hab
      have h' := congrFun (congrArg Prod.snd hab) i
      simp only [path,ev,Pi.smul_apply,smul_eq_mul] at h'
      exact mul_right_cancel₀ hi h'
    intro n hn
    rw [eval_C,eval_C,ev,← e,h,zero_add]
    exact ⟨rfl,rfl⟩
  have fin := fixed_finite Q.symm Q.pos (no he) nc (m - eval 0 Q.c)
  apply (fin.image (fun v => ((x,t),v))).subset
  rintro ⟨b,v⟩ ⟨hb,hv⟩
  change b = (x,t) at hb
  subst b
  refine ⟨v,?_,rfl⟩
  change cost Q.H Q.b Q.d 0 v ≤ m - eval 0 Q.c
  rw [le_sub_iff_add_le,e]
  exact hv

end Sheet
namespace Cubic
open Squares.One.Lattice
variable {I : Type} [Fintype I] {f : MvPolynomial (Var I) ℤ}

theorem point (h : f.totalDegree ≤ 3) (x t : ℤ) :
    Resolved (domain I {(x,t)}) (value f) :=
  resolve h (singleton_nonempty _) (fun _ => Sheet.regular_point _ x t)

theorem vertical (h : f.totalDegree ≤ 3) (x t : ℤ) :
    Resolved (domain I (Sheet.column (C t) x)) (value f) :=
  resolve h ⟨(x,t),⟨by simp [Sheet.epi],rfl⟩⟩ (fun _ => Sheet.regular_column _ _ _)

end Cubic
end Squares.One
