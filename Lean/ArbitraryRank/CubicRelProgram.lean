import CubicRelTest
import CubicCoordinates

/-! The root and growth certificates compile into ordered-field tests on finite input data. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois



variable {D : Dialect} {A : Context} {u d n m b a : A → ℕ} {y : A → ℝ*}

theorem equationProgram (hu : Knows A u) (hd : Knows A d) (ha : Knows A a) (hy : Expr D A y) :
    Says D A (fun p => Equation (u p) (d p) (series (a p)) (y p)) := by
  have hx := (Expr.nat (D := D) hu).mul hy
  let t (p : A) (i : ℕ) := (series (a p) i : ℝ*) * ((u p : ℝ*) * y p)^i
  have ht : Expr D A (fun p => ∑ i : Fin (d p+1), t p i.val) := by
    refine Expr.sum hd.succ ?_
    intro B j i hi
    exact (Expr.signed ((j.known ha).field hi)).mul ((hx.pull j).pow hi)
  exact ((hx.pow hd.succ).eq ht).congr fun p => by rw [Fin.sum_univ_eq_sum_range (t p)];rfl

theorem massProgram (hd : Knows A d) (ha : Knows A a) :
    Expr D A (fun p => (mass (d p) (series (a p)) : ℝ*)) := by
  let t (p : A) (i : ℕ) := |(series (a p) i : ℝ*)|
  have ht : Expr D A (fun p => ∑ i : Fin (d p+1), t p i.val) := by
    refine Expr.sum hd.succ ?_
    intro B j i hi
    exact (Expr.signed ((j.known ha).field hi)).abs
  refine ht.congr fun p => ?_
  rw [Fin.sum_univ_eq_sum_range (t p),mass,Nat.cast_sum]
  simp only [t,Nat.cast_natAbs,Int.cast_abs]

theorem limitProgram (hu : Knows A u) (hd : Knows A d) (hn : Knows A n)
    (hm : Knows A m) (ha : Knows A a) :
    Expr D A (fun p => (limit (u p) (d p) (n p) (m p) (series (a p)) : ℝ*)) := by
  have hh := ((Expr.nat (D := D) hu).add (massProgram hd ha)).pow hn
  have ht := ((Expr.nat (Reads.const 2)).mul hh).pow (hd.succ.pow hn)
  refine (((hh.mul ht).add Expr.one).pow hm).congr fun p => ?_
  simp [limit,width,house,scale]

#print axioms equationProgram
#print axioms massProgram
#print axioms limitProgram
end CubicMin.Machine.Relation
