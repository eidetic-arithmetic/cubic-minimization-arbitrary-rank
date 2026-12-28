import Squares.Differences3

/-!
Integer homogenization, including denominator zero. Multiplication by
two gives an expression using only three cost evaluations. The option
index holds the common denominator independently of the numerator.
-/

namespace Squares.One.Search
open Curve Polynomial
variable {I : Type}

def polar (f : (I → ℤ) → ℤ) (b : ℤ) (v : I → ℤ) :=
  (1+b)*f v + (1-b)*f (-v) + 2*(b^2-1)*f 0

def extend (b : ℤ) (v : I → ℤ) : Option I → ℤ
  | none => b
  | some i => v i

namespace Family
variable (Q : Family I)

def lines (a : Curve) : Option I → Option I → Curve
  | none, none => Q.c + a
  | none, some i | some i, none => Q.b i
  | some i, some j => Q.G i j

def homogeneous (a : Curve) : Family (Option I) where
  G := Q.lines a
  b _ := k 0
  c := k 0
  symm i j n := by cases i <;> cases j <;> first | rfl | exact Q.symm _ _ _

variable [Fintype I]

theorem homogeneous_val (a : Curve) (n b : ℤ) (v : I → ℤ) :
    2*(Q.homogeneous a).val n (extend b v) =
      polar (Q.val n) b v + 2*b^2*a n := by
  have e (u : I → ℤ) :
      ∑ i, u i * b = (∑ i, u i)*b := (Finset.sum_mul _ _ _).symm
  have t : ∑ i, Q.b i n * b * v i = (∑ i, Q.b i n * v i)*b := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [polar,val,value,row,priceAt,homogeneous,Fintype.sum_option,
    Finset.sum_add_distrib,lines,extend,k_run,plus_run,Pi.neg_apply,Pi.zero_apply,
    zero_mul,mul_zero,Finset.sum_const_zero,mul_neg,neg_mul,neg_neg,
    Finset.sum_neg_distrib,t,e]
  ring

variable [DecidableEq I]

def transform (d : ℤ) (t : Curve) (Z : I → Curve) : Option I → Option I → Curve
  | none, none => k d
  | none, some i => -Z i
  | some _, none => k 0
  | some i, some j => if i = j then k d * t else k 0

def push (d : ℤ) (t : Curve) (Z : I → Curve) (a : Curve) :=
  ((Q.homogeneous a).grid (transform d t Z) 0).scale (k 2)

def numerator (d t : ℤ) (Z : I → ℤ) (u : Option I → ℤ) : I → ℤ :=
  fun i => d*t*u (some i) - u none*Z i

theorem push_val (d : ℤ) (t : Curve) (Z : I → Curve) (a : Curve) (n : ℤ)
    (u : Option I → ℤ) :
    (Q.push d t Z a).val n u =
    polar (Q.val n) (d*u none) (numerator d (t n) (fun i => Z i n) u) + 2*(d*u none)^2*a n := by
  have e : atGrid (0 : Option I → ℤ) (frame (transform d t Z)) n u =
      extend (d*u none) (numerator d (t n) (fun i => Z i n) u) := by
    funext i
    cases i with
    | none => simp [atGrid,Fintype.sum_option,frame,transform,extend,mul_comm]
    | some j =>
      simp [atGrid,Fintype.sum_option,frame,transform,extend,numerator,apply_ite Curve.run,
        ite_apply,mul_ite]
      ring
  rw [push,scale_val,grid_val,k_run,e,homogeneous_val]

end Family
end Squares.One.Search
