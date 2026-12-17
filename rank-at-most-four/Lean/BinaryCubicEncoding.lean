import BinaryQuadraticMinimum
import CubicPolynomialEncoding

/-! The binary algorithms and the general H-polyhedron solver use equivalent
input syntax. Collecting equal monomials preserves evaluation even if the
sparse input uses repeated indices, arbitrary ordering, or zero coefficients. -/
namespace BinaryCubicEncoding
open CubicPolyhedra BinaryCriticalRays

def bideg : Monomial 2 → ℕ × ℕ
  | .constant => (0,0)
  | .linear i => (1-i.val,i.val)
  | .quadratic i j => (2-(i.val+j.val),i.val+j.val)
  | .cubic i j k => (3-(i.val+j.val+k.val),i.val+j.val+k.val)

def coeff (f : Objective 2) (i j : ℕ) : ℚ :=
  (f.map fun t => if bideg t.2=(i,j) then t.1 else 0).sum

def collect (f : Objective 2) : BinaryCoerciveMinimum.Objective :=
  ⟨⟨coeff f 0 3,coeff f 1 2,coeff f 2 1,coeff f 3 0⟩,
    coeff f 2 0,coeff f 1 1,coeff f 0 2,coeff f 1 0,coeff f 0 1,coeff f 0 0⟩

def point (z : ℕ × ℕ) : Point 2 := ![(z.1:ℤ),(z.2:ℤ)]

theorem coeff_cons (q : ℚ) (m : Monomial 2) (ts : Objective 2) (i j : ℕ) :
    coeff ((q,m)::ts) i j = (if bideg m=(i,j) then q else 0)+coeff ts i j := by
  simp only [coeff,List.map_cons,List.sum_cons]

theorem collect_eval (f : Objective 2) (z : ℕ × ℕ) :
    BinaryCoerciveMinimum.eval (collect f) z=evaluate f (point z) := by
  induction f with
  | nil => simp [collect,coeff,BinaryCoerciveMinimum.eval,formQ,cubic,evaluate]
  | cons t ts ih =>
    rcases t with ⟨q,m⟩
    change _ = q*m.eval (point z) + evaluate ts (point z)
    rw [← ih]
    simp only [collect,BinaryCoerciveMinimum.eval,formQ,cubic,coeff_cons]
    cases m with
    | constant => norm_num [bideg,Monomial.eval,Prod.ext_iff]; ring
    | linear i => fin_cases i <;> norm_num [bideg,Monomial.eval,point,Prod.ext_iff] <;> ring
    | quadratic i j => fin_cases i <;> fin_cases j <;>
        norm_num [bideg,Monomial.eval,point,Prod.ext_iff] <;> ring
    | cubic i j k => fin_cases i <;> fin_cases j <;> fin_cases k <;>
        norm_num [bideg,Monomial.eval,point,Prod.ext_iff] <;> ring

theorem mathlib_eval (f : Objective 2) (z : ℕ × ℕ) :
    MvPolynomial.eval (fun i => (point z i:ℚ)) (asPolynomial f) =
      BinaryCoerciveMinimum.eval (collect f) z :=
  (polynomial_semantics _ _).trans (collect_eval ..).symm

end BinaryCubicEncoding
