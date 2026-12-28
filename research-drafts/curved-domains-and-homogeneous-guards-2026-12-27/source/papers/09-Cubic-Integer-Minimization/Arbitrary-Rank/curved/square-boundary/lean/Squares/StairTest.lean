import Squares.CompareBand
import Squares.Differences3

/-!
The tests for a common step D and free translation j. Guessing an
incorrect pair cannot lead to a false positive, even for pencils whose
adjusted cubic term is positive.
-/

namespace Squares.One.Search
open Polynomial Set Curve Cubic

variable {I : Type} [Fintype I]

def climb (F : Sheet I) (x t D : ℤ) (v j : I → ℤ) (i : ℤ) :=
  F.val (x,t+D*i) (v+i • j)

def StairTest (strict : Bool) (F : Sheet I) (s : ℤ[X]) (D : ℤ) (j : I → ℤ) (x : ℤ) :=
  ∀ r : Set.Ico 0 D, ∀ v, Ready (toll strict) (climb F x (eval x s + r) D v j)

namespace Cost
variable (G : Input I) (h : Core G.base)

include h in
theorem climb_degree (x t D : ℤ) (v j : I → ℤ) :
    Has 3 (climb (sheet h) x t D v j) := by
  let T := k t + k D*var
  let V := fun r => k (v r) + var * k (j r)
  have h1 (w : Var I) : (join (k x) T V w).deg ≤ 1 := by
    cases w with
    | x => exact Nat.zero_le _
    | t | free _ => exact le_rfl
  obtain ⟨p,hp,ep⟩ := G.has_path _ h1
  refine ⟨C 2*p,(natDegree_C_mul_le _ _).trans hp,fun i => ?_⟩
  have eq : (fun w => join (k x) T V w i) = join x (t+D*i) (v+i • j) := by
    funext w
    cases w <;> rfl
  simp only [eval_mul,eval_C,← ep,eq]
  rfl

include h in
theorem stair_moves {strict : Bool} {D x : ℤ} {j : I → ℤ} {s : ℤ[X]} (hD : 0 < D)
    (test : StairTest strict (sheet h) s D j x) : Moves strict (sheet h) s D x := by
  let S : Stair ℤ (I → ℤ) := ⟨fun a => eval a s,D,by omega,j⟩
  intro t ht v
  obtain ⟨⟨a,u,w⟩,hu,k,hk,e⟩ := S.split ⟨x,t,v⟩ ht
  change Site.mk a (u+D*k) (w+k • j) = Site.mk x t v at e
  injection e with ex et ev
  subst a t v
  change eval x s ≤ u ∧ u < eval x s + D at hu
  have e' := test ⟨u-eval x s,by simp only [mem_Ico]; omega⟩ w
  change Ready (toll strict) (climb (sheet h) x (eval x s+(u-eval x s)) D w j) at e'
  rw [add_sub_cancel] at e'
  refine ⟨u,w,k,(Sheet.mem_band s).mpr hu,hk,rfl,?_⟩
  simpa only [climb,mul_zero,add_zero,zero_smul] using
    e'.pays (G.climb_degree h x u D w j) k hk

variable [DecidableEq I] (strict : Bool) (s : Curve) (D : ℤ) (j : I → ℤ)

def stairRay (x : Curve) :
    Seek (∀ n ≥ 0, StairTest strict (sheet h) s.poly D j (x n)) :=
  (Seek.all fun r : Set.Ico 0 D =>
    Family.steps (toll strict) (fun i =>
      (G.onBase h x (s.subst x + k r + k (D*i))).translate (i • j))).iff (by
        simp only [StairTest,Family.translate_val,base_val,eval_poly,plus_run,k_run,subst_run]
        exact ⟨fun a n hn r v => a r n hn v,fun a r n hn v => a n hn r v⟩)

end Cost
end Squares.One.Search
