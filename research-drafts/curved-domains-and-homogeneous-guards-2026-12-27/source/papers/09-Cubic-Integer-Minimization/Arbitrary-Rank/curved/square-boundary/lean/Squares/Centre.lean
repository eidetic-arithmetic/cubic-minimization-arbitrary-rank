import Squares.Breakpoints

/-!
Completion of the square with a variable polynomial matrix. A common
denominator on the linear part absorbs earlier rational substitutions.
-/
noncomputable section
namespace Squares.One
open Polynomial Matrix Filter

variable {I : Type} [Fintype I] [DecidableEq I]

def price (b : I → ℤ[X]) (d x : ℤ) (i : I) : ℚ := (↑(eval x (b i) : ℤ) : ℚ) / d

def centreNum (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (i : I) :=
  -∑ k, G.adjugate i k * b k

def centre (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d x : ℤ) (i : I) :=
  fracEval (centreNum G b i) (G.det * C d) x

theorem centre_dual (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d x : ℤ) (i : I) :
    centre G b d x i = -∑ k, dual G x k i * price b d x k := by
  simp only [centre,fracEval,centreNum,dual,price,eval_mul,eval_C,eval_neg,eval_finsetSum,
    Int.cast_neg,Int.cast_sum,Int.cast_mul,div_eq_mul_inv,neg_mul,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem centre_id (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d x : ℤ) (hx : eval x G.det ≠ 0)
    (v : I → ℚ) : bil (atQ G x) v (centre G b d x) = -lin (price b d x) v := by
  have e : bil (atQ G x) v (centre G b d x) =
      -∑ k, price b d x k * bil (atQ G x) v (dual G x k) := by
    simp only [bil,centre_dual,mul_neg,Finset.sum_neg_distrib,Finset.mul_sum]
    congr 1
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    exact Finset.sum_congr rfl fun j _ => by ring
  simpa only [dual_id G x hx,lin] using e

theorem cost_identity (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d x : ℤ) (hx : eval x G.det ≠ 0)
    (hs : ∀ i j, G i j = G j i) (v : I → ℚ) :
    bil (atQ G x) (fun i => v i - centre G b d x i) (fun i => v i - centre G b d x i) =
    quad (atQ G x) (price b d x) 0 v +
      bil (atQ G x) (centre G b d x) (centre G b d x) := by
  have s : ∀ i j, atQ G x i j = atQ G x j i := by
    intro i j
    unfold atQ
    rw [hs i j]
  have e := bil_shift (atQ G x) v (centre G b d x) v (centre G b d x) 1
  rw [bil_comm s (centre G b d x) v, centre_id G b d x hx] at e
  have hs1 : shift 1 v (centre G b d x) = fun i => v i - centre G b d x i := by
    funext i
    simp [shift]
  simpa [hs1,quad,sub_neg_eq_add,← neg_add,← two_mul] using e

omit [DecidableEq I] in
def Optimal (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d x : ℤ) (z : I → ℤ) :=
  ∀ w : I → ℤ, quad (atQ G x) (price b d x) 0 (fun i => (z i : ℚ)) ≤
    quad (atQ G x) (price b d x) 0 (fun i => (w i : ℚ))

theorem Optimal.nearest {G : Matrix I I ℤ[X]} {b : I → ℤ[X]} {d x : ℤ} {z : I → ℤ}
    (hz : Optimal G b d x z) (hx : eval x G.det ≠ 0) (hs : ∀ i j, G i j = G j i) :
    Nearest (atQ G x) (centre G b d x) z := by
  intro w
  rw [cost_identity G b d x hx hs (fun i => (z i : ℚ)),
      cost_identity G b d x hx hs (fun i => (w i : ℚ))]
  exact add_le_add_left (hz w) _

end Squares.One
