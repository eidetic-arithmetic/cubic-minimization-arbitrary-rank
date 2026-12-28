import Squares.MarginTest

/-!
For a fixed numerator and denominator the cross-multiplied difference
is still cubic in the height increment. The claim uses only the degree
of the original input and holds for every guessed correction.
-/

namespace Squares.One.Search.Cost
open Polynomial Curve Family Cubic
variable {I : Type} [Fintype I] (G : Input I) (h : Core G.base)
include h

theorem mobile_degree (x s d : ℤ) (Z : I → ℤ) (u : Option I → ℤ) :
    Has 3 (fun i => mobile (sheet h) x d Z u (s+i)) := by
  let f := sheet h
  let b := d * u none
  let v := numerator d s Z u
  let j := fun a => d*u (some a)
  let q (w l : I → ℤ) : Curve :=
    ⟨climb f x s 1 w l,3,G.climb_degree h x s 1 w l⟩
  let R := k (1+b)*q v j + k (1-b)*q (-v) (-j) + k (2*(b^2-1))*q 0 0
  have e : R.run = fun i => mobile f x d Z u (s+i) := by
    funext i
    have a : numerator d (s+i) Z u = v+i • j := by
      funext z
      simp only [v,j,numerator,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have a' : -(v+i • j) = -v+i • (-j) := by rw [smul_neg]; abel
    change (1+b)*climb f x s 1 v j i + (1-b)*climb f x s 1 (-v) (-j) i +
      2*(b^2-1)*climb f x s 1 0 0 i = _
    simp only [climb,one_mul,smul_zero,add_zero,mobile,polar,a,a',b]
  rw [← show R.run = (fun i => mobile (sheet h) x d Z u (s+i)) from e]
  exact R.ok

variable [DecidableEq I]

theorem gap_degree (x s d : ℤ) (Z : I → ℤ) (u : Option I → ℤ) :
    Has 3 (gap (sheet h) x s d Z u) := by
  let M : Curve := ⟨_,3,G.mobile_degree h x s d Z u⟩
  let T := k s + var
  let B := k (mobile (sheet h) x d Z u s) +
    k (2*(d*u none)^2) * (var * k (reserve (sheet h) x s))
  exact (k s * k s * M - T*T*B).ok

theorem gap_nonneg {d x : ℤ} {Z : I → Curve} {s : ℤ[X]}
    (a : MarginTest (sheet h) s d Z x) (u : Option I → ℤ) (i : ℤ) (hi : 0 ≤ i) :
    0 ≤ gap (sheet h) x (eval x s) d (atVec Z x) u i := by
  have base (y : ℤ) (v : I → ℤ) :
      gap (sheet h) x y d v u 0 = 0 := by simp [gap]
  simpa only [base,zero_mul,add_zero] using
    (a.2 u).pays (G.gap_degree h x (eval x s) d (atVec Z x) u) i hi

end Squares.One.Search.Cost
