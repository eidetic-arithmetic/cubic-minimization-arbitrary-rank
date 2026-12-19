import CubicRealArithmetic

/-! Univariate polynomials varying with the remaining coordinates.
Degrees may drop at specialization, including to the zero polynomial.
The coefficient circuits and degree bounds are uniform. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
open Polynomial
variable {Γ ι : Type} {f : Env Γ → ℝ} {p q : Env Γ → ℝ[X]}

structure Series (p : Env Γ → ℝ[X]) where
  bound : ℕ
  degree : ∀ y, (p y).natDegree ≤ bound
  coeff : ∀ i, Code fun y => (p y).coeff i

namespace Series

def congr (a : Series p) (he : ∀ y, p y = q y) : Series q := funext he ▸ a

def const (a : Code f) : Series fun y => C (f y) where
  bound := 0
  degree _ := by simp
  coeff i := by
    by_cases h : i = 0
    · exact a.congr fun _ => by simp [h]
    · exact Code.zero.congr fun _ => by simp [coeff_C,h]

def zero : Series fun _ : Env Γ => 0 :=
  (const Code.zero).congr fun _ => map_zero _
def one : Series fun _ : Env Γ => 1 :=
  (const Code.one).congr fun _ => map_one _

def variableX : Series fun _ : Env Γ => X where
  bound := 1
  degree _ := by simp
  coeff i := by
    by_cases h : 1 = i
    · exact Code.one.congr fun _ => by simp [coeff_X,h]
    · exact Code.zero.congr fun _ => by simp [coeff_X,h]

def add (a : Series p) (b : Series q) : Series fun y => p y + q y where
  bound := max a.bound b.bound
  degree y := (natDegree_add_le ..).trans (max_le_max (a.degree y) (b.degree y))
  coeff i := ((a.coeff i).add (b.coeff i)).congr fun _ => (coeff_add ..).symm

def sub (a : Series p) (b : Series q) : Series fun y => p y - q y where
  bound := max a.bound b.bound
  degree y := (natDegree_sub_le ..).trans (max_le_max (a.degree y) (b.degree y))
  coeff i := ((a.coeff i).sub (b.coeff i)).congr fun _ => (coeff_sub ..).symm

def mul (a : Series p) (b : Series q) : Series fun y => p y * q y where
  bound := a.bound + b.bound
  degree y := natDegree_mul_le.trans (Nat.add_le_add (a.degree y) (b.degree y))
  coeff i :=
    (Code.sum (Finset.antidiagonal i) fun j =>
      (a.coeff j.1).mul (b.coeff j.2)).congr fun _ => (coeff_mul ..).symm

def deriv (a : Series p) : Series fun y => derivative (p y) where
  bound := a.bound - 1
  degree y := (natDegree_derivative_le _).trans (Nat.sub_le_sub_right (a.degree y) 1)
  coeff i := ((a.coeff (i+1)).mul ((Code.nat i).add Code.one)).congr
    fun _ => (coeff_derivative ..).symm

def pow (a : Series p) : ∀ n : ℕ, Series (fun y => p y ^ n)
  | 0 => one.congr fun _ => (pow_zero _).symm
  | n+1 => ((a.pow n).mul a).congr fun _ => (pow_succ ..).symm

variable {u : ι → Env Γ → ℝ[X]}
def listSum (a : ∀ i, Series (u i)) : ∀ s : List ι,
    Series fun y => (s.map fun i => u i y).sum
  | [] => zero
  | i::s => (a i).add (listSum a s)

def listProd (a : ∀ i, Series (u i)) : ∀ s : List ι,
    Series fun y => (s.map fun i => u i y).prod
  | [] => one
  | i::s => (a i).mul (listProd a s)

def sum (s : Finset ι) (a : ∀ i, Series (u i)) : Series fun y => ∑ i ∈ s, u i y :=
  (listSum a s.toList).congr fun _ => by rw [Finset.sum_map_toList]

def prod (s : Finset ι) (a : ∀ i, Series (u i)) : Series fun y => ∏ i ∈ s, u i y :=
  (listProd a s.toList).congr fun _ => by rw [Finset.prod_map_toList]

#print axioms mul
end Series
end CubicMin.RealQE
