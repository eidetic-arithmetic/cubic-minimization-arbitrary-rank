import Squares.PolarGrid
import Squares.TailTests

/-!
At the bottom s and each of the next three heights, read the homogeneous
quadratic with denominator d times the last coordinate. Compare after
multiplying by the other height squared. Nothing is divided in the test.
-/

namespace Squares.One.Search
open Polynomial Curve Family Cubic
variable {I : Type} [Fintype I]

def mobile (F : Sheet I) (x d : ℤ) (Z : I → ℤ) (u : Option I → ℤ) (t : ℤ) :=
  polar (F.val (x,t)) (d*u none) (numerator d t Z u)

variable [DecidableEq I]

def gap (F : Sheet I) (x s d : ℤ) (Z : I → ℤ) (u : Option I → ℤ) (i : ℤ) :=
  s*s*mobile F x d Z u (s+i) -
    (s+i)*(s+i)*(mobile F x d Z u s + 2*(d*u none)^2*(i*reserve F x s))

def MarginTest (F : Sheet I) (s : ℤ[X]) (d : ℤ) (Z : I → Curve) (x : ℤ) :=
  0 < eval x s ∧ ∀ u, Ready 0 (gap F x (eval x s) d (atVec Z x) u)

namespace Cost
variable (G : Input I) (h : Core G.base)

def budget (x t : Curve) : Curve :=
  let Q := G.onBase h x t
  let r (v : I → ℤ) := Q.read var (fun j => k (v j))
  k 1 + total (fun i => r (axisZ i) + r (-axisZ i) - k 2 * r 0)

theorem budget_run (x t : Curve) (n : ℤ) :
    G.budget h x t n = reserve (sheet h) (x n) (t n) := by
  have e (v : I → ℤ) :
      (G.onBase h x t).read var (fun j => k (v j)) n =
        (sheet h).val (x n,t n) v := G.base_val h x t n v
  simp only [budget,plus_run,k_run,total_run,Curve.sub_run,prod_run,e,reserve]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold polar
  ring

def compareAt (x s : Curve) (d : ℤ) (Z : I → Curve) (i : ℤ) :=
  let t := s+k i
  (((G.onBase h x t).push d t Z (k 0)).scale (s*s)).minus
    (((G.onBase h x s).push d s Z (k i*G.budget h x s)).scale (t*t))

theorem compareAt_val (x s : Curve) (d : ℤ) (Z : I → Curve) (i n : ℤ) (u : Option I → ℤ) :
    (G.compareAt h x s d Z i).val n u = gap (sheet h) (x n) (s n) d (atVec Z n) u i := by
  have eq (x t : Curve) : (G.onBase h x t).val n = (sheet h).val (x n,t n) :=
    funext (G.base_val h x t n)
  simp only [compareAt,minus_val,scale_val,push_val,budget_run,eq,prod_run,
    plus_run,k_run,mul_zero,add_zero,gap,mobile]
  rfl

def marginRay (s : Curve) (d : ℤ) (Z : I → Curve) (x : Curve) :
    Seek (∀ n ≥ 0, MarginTest (sheet h) s.poly d Z (x n)) :=
  (((k 0).lt (s.subst x)).joinRay
    (steps 0 (G.compareAt h x (s.subst x) d (fun i => (Z i).subst x)))).iff (by
      simp only [MarginTest,compareAt_val,subst_run,k_run,eval_poly]
      exact Iff.rfl)

end Cost
end Squares.One.Search
