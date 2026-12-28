import Squares.Homogeneous
import Squares.Extract

/-!
The cross-multiplied cost and the rounding budget can be read on the
integer grid, even when the internal pencil has a rational offset.
-/

noncomputable section
namespace Squares.One.Search
open Polynomial Pencil
variable {I : Type} [Fintype I] {P : Pencil (I → ℚ)} {d : Price (I → ℚ)}
  {F : Sheet I} {e : I → ℚ}

def reserve [DecidableEq I] (F : Sheet I) (x t : ℤ) :=
  1 + ∑ i, polar (F.val (x,t)) 0 (axisZ i)

def rawHom (P : Pencil (I → ℚ)) (d : Price (I → ℚ)) (x : ℤ) (t b : ℚ) (v : I → ℚ) :=
  P.H x t v v + 2*b*P.price d x t v + b^2*P.scalar x t

theorem polar_grid (g : P.Grid F d e) (x t b : ℤ) (u : I → ℤ) :
    (polar (F.val (x,t)) b u : ℚ) =
      2 * rawHom P d x t b ((b:ℚ) • ((t:ℚ) • e) + castGrid u) := by
  have neg : castGrid (-u) = -castGrid u := by ext; simp [castGrid]
  have zero : castGrid (0 : I → ℤ) = 0 := by ext; simp [castGrid]
  unfold polar
  push_cast
  rw [← g,← g,← g,neg,zero]
  simp only [rawHom,raw,add_zero,map_add,map_smul,map_neg,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.neg_apply,smul_eq_mul]
  ring

theorem polar_frac (g : P.Grid F d 0) (x t b : ℤ) (u : I → ℤ) (v : I → ℚ)
    (hu : castGrid u = (b:ℚ) • v) :
    (polar (F.val (x,t)) b u : ℚ) = 2 * (b:ℚ)^2 * P.raw d x t v := by
  rw [polar_grid g,hu]
  simp only [smul_zero,zero_add,rawHom,raw,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

variable [DecidableEq I]

theorem reserve_eq (g : P.Grid F d e) (x t : ℤ) :
    (reserve F x t : ℚ) = 1 + 8*P.margin x t := by
  have axis (i : I) : castGrid (axisZ i) = delta i := by
    funext j
    by_cases hi : j=i <;> simp [castGrid,axisZ,delta,hi]
  rw [← P.sum_diag]
  simp only [reserve,Int.cast_add,Int.cast_one,Int.cast_sum,polar_grid g,axis,
    Int.cast_zero,zero_smul,zero_add,rawHom,mul_zero,zero_mul,add_zero,
    zero_pow (by decide : 2 ≠ 0),← Finset.mul_sum]
  ring

end Squares.One.Search
