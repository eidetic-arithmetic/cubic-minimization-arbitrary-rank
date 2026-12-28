import Squares.Routes
import Squares.Classification

/-! Finite rational linear combinations of signed cubics. The common
denominator and the integral evaluator are both computational data. -/

namespace Squares.One.Search
open MvPolynomial
variable {I J K : Type}

def Cost.sum [Fintype K] (f : K → Cost I) : Cost I where
  run z := ∑ i, f i z
  valid := by
    classical
    have v (i) := (f i).valid
    choose p hp ep using v
    exact ⟨∑ i, p i,totalDegree_finsetSum_le (fun i _ => hp i),fun z => by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => ep i _⟩

@[simp] theorem Cost.sum_run [Fintype K] (f : K → Cost I) (z : I → ℤ) :
    Cost.sum f z = ∑ i, f i z := rfl

@[simp] theorem Cost.mul_run (a : ℤ) (F : Cost I) (z : I → ℤ) :
    F.mul a z = a*F z := rfl

@[simp] theorem Cost.monom_run (a : ℤ) (l : List I) (h : l.length ≤ 3) (z : I → ℤ) :
    Cost.monom a l h z = a*(l.map z).prod := rfl

def Route.ofAdd [Fintype J] (g : (J → ℤ) → I → ℤ)
    (h : ∀ v w, g (v+w) + g 0 = g v + g w) : Route J I where
  run := g
  affine := by
    obtain ⟨A,ha,e⟩ := Lattice.affine_polynomials g h
    exact ⟨A,ha,e.symm⟩

structure PriceList (I : Type) where
  num : Cost I
  den : ℕ
  pos : 0 < den

namespace PriceList

def val (f : PriceList I) (z : I → ℤ) : ℚ := (f.num z:ℚ)/f.den

def integerize (d : ℕ) (a : ℚ) : ℤ := a.num * (d / a.den : ℕ)

theorem integerize_eq {a : ℚ} {d : ℕ} (h : a.den ∣ d) :
    (integerize d a:ℚ) = (d:ℚ)*a := by
  have e : (d:ℚ) = a.den * ((d / a.den : ℕ):ℚ) := by exact_mod_cast (Nat.mul_div_cancel' h).symm
  unfold integerize
  rw [Int.cast_mul,Int.cast_natCast,← Rat.mul_den_eq_num]
  nth_rw 1 [e]
  ring

variable [Fintype K] (p : K → ℚ) (f : K → Cost I)

def linear : PriceList I :=
  let d := ∏ i, (p i).den
  ⟨Cost.sum fun i => (f i).mul (integerize d (p i)),d,
    Finset.prod_pos fun i _ => (p i).den_pos⟩

theorem linear_num (z) :
    ((linear p f).num z:ℚ) = ((linear p f).den:ℚ) * ∑ i, p i * (f i z:ℚ) := by
  simp only [linear,Cost.sum_run,Cost.mul_run,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integerize_eq (Finset.dvd_prod_of_mem (fun j => (p j).den) hi),mul_assoc]

theorem linear_val (z) : (linear p f).val z = ∑ i, p i * (f i z:ℚ) := by
  rw [val,linear_num,mul_div_cancel_left₀ _ (by exact_mod_cast (linear p f).pos.ne')]

end PriceList
end Squares.One.Search
