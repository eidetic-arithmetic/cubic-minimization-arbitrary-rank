import CubicQAlgebraic

/-! Uniform definition of a real algebraic literal by a formula over the prime field. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical

variable {A B C : Zone}

variable {c : A → ℕ} {x : A → ℝ}

theorem Expr.int (h : Seen A c) : Expr A (fun p => (integer (c p) : ℝ)) :=
  ((Expr.nat h.first).sub (Expr.nat h.second)).congr fun _ => by simp [integer]

theorem Expr.rat (h : Seen A c) : Expr A (fun p => (QE.rat (c p) : ℝ)) :=
  ((Expr.int h.first).div (Expr.nat h.second.succ)).congr fun _ => by simp [QE.rat]

theorem Expr.polyOf (h : Seen A c) (hx : Expr A x) :
    Expr A (fun p => Polynomial.aeval (x p) (QE.polyOf (c p))) := by
  refine (Expr.sum (f := fun p i => (QE.rat (fieldAt (c p) i) : ℝ) * (x p)^i)
    h.fields.length ?_).congr ?_
  · exact fun j _ hi _ => (Expr.rat ((j.see h).field hi)).mul ((hx.pull j).pow hi)
  intro p
  simp [QE.polyOf,map_sum]

theorem Says.root (h : Seen A c) (hx : Expr A x) : Says A (fun p => QE.root (c p) (x p)) :=
  ((Expr.rat h.first).lt hx).and ((hx.lt (Expr.rat h.second.first)).and
    ((Expr.polyOf h.second.second hx).eq Expr.zero))

theorem Says.number (h : Seen A c) (hx : Expr A x) :
    Says A (fun p => QE.number (c p) = x p) :=
  Says.describe (P := fun p => QE.root (c p))
    (Says.root h hx) (Says.root (previous h) Expr.top)
    (Says.root (previous (previous h)) Expr.top) hx

#print axioms Expr.polyOf
#print axioms Says.number
end CubicMin.Machine.QE
