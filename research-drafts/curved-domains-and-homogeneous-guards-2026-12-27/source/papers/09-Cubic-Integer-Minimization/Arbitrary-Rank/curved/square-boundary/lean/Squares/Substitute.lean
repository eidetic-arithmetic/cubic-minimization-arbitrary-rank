import Squares.Radical

/-!
Polynomial substitution on a finite-index cover. Passing to a residue
adds both a constant and a polynomial linear term to the smaller fibre.
-/
noncomputable section
namespace Squares.One
open Polynomial

variable {K I : Type} [Fintype K] [Fintype I]

def pen (H : Matrix K K ℤ[X]) (b : K → ℤ[X]) (d : ℤ) (v : K → ℤ[X]) :=
  C d * pair H v v + 2 * plin b v

def embed (z : K → ℤ) := fun i => C (z i)
def evalVec (x : ℤ) (v : K → ℤ[X]) := fun i => eval x (v i)

theorem eval_pen (H : Matrix K K ℤ[X]) (b : K → ℤ[X]) (d x : ℤ) (v : K → ℤ[X]) :
    eval x (pen H b d v) = cost H b d x (evalVec x v) := by
  simp only [pen,pair,plin,cost,evalVec,eval_add,eval_mul,eval_C,eval_ofNat,eval_finsetSum]

omit [Fintype K] in
@[simp] theorem eval_embed (x : ℤ) (z : K → ℤ) : evalVec x (embed z) = z := by
  funext i
  simp [evalVec,embed]

def atGrid (r : K → ℤ) (v : I → K → ℤ[X]) (x : ℤ) (y : I → ℤ) (k : K) :=
  r k + ∑ i, y i * eval x (v i k)

omit [Fintype K] in
theorem eval_grid (r : K → ℤ) (v : I → K → ℤ[X]) (x : ℤ) (y : I → ℤ) :
    evalVec x (embed r + combination v (embed y)) = atGrid r v x y := by
  funext k
  simp only [evalVec,embed,combination,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,eval_add,eval_C,eval_finsetSum,eval_mul,atGrid]

def translated (H : Matrix K K ℤ[X]) (b : K → ℤ[X]) (d : ℤ) (r : K → ℤ)
    (v : I → K → ℤ[X]) (i : I) :=
  C d * pair H (embed r) (v i) + plin b (v i)

theorem gram_value {H : Matrix K K ℤ[X]} (v : I → K → ℤ[X]) (a : I → ℤ[X]) :
    pair H (combination v a) (combination v a) = pair (gram H v) a a := by
  rw [pair_left]
  simp only [pair_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by simp only [gram,Matrix.of_apply]; ring

theorem grid_identity {H : Matrix K K ℤ[X]} (hs : ∀ i j, H i j = H j i) (b : K → ℤ[X])
    (d : ℤ) (r : K → ℤ) (v : I → K → ℤ[X]) (a : I → ℤ[X]) :
    pen H b d (embed r + combination v a) =
      pen H b d (embed r) + pen (gram H v) (translated H b d r v) d a := by
  have e : plin (translated H b d r v) a =
      C d * pair H (embed r) (combination v a) + plin b (combination v a) := by
    rw [pair_right,plin_comb,plin,Finset.mul_sum,← Finset.sum_add_distrib]
    simp only [translated]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold pen
  rw [expand hs,gram_value,plin_add,e]
  ring

theorem grid_cost {H : Matrix K K ℤ[X]} (hs : ∀ i j, H i j = H j i) (b : K → ℤ[X])
    (d : ℤ) (r : K → ℤ) (v : I → K → ℤ[X]) (x : ℤ) (y : I → ℤ) :
    cost H b d x (atGrid r v x y) =
      cost H b d x r + cost (gram H v) (translated H b d r v) d x y := by
  simpa only [eval_add,eval_pen,eval_grid,eval_embed] using
    congrArg (eval x) (grid_identity hs b d r v (embed y))

def Formula.lift (r : K → ℤ) (v : I → K → ℤ[X]) (F : Formula I) : Formula K where
  d := F.d
  pos := F.pos
  num := fun k => C F.d * C (r k) + ∑ i, F.num i * v i k

omit [Fintype K] in
theorem Formula.Fits.lift {F : Formula I} {x : ℤ} {y : I → ℤ}
    (h : F.Fits x y) (r : K → ℤ) (v : I → K → ℤ[X]) :
    (Formula.lift r v F).Fits x (atGrid r v x y) := by
  intro k
  unfold Fits at h
  simp only [Formula.lift,atGrid,eval_add,eval_mul,eval_C,eval_finsetSum,← h,
    mul_add,Finset.mul_sum,mul_assoc]

end Squares.One
