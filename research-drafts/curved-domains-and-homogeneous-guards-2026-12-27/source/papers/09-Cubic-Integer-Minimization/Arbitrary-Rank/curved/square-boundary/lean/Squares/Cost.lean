import Squares.Family
import Squares.OneSquare

/-!
A cubic input is an evaluator with evidence of total degree at most three.
It can be assembled directly from signed monomials. No decomposition into
a pencil, or signs of any of its coefficients, are input data.
-/

namespace Squares.One.Search
open Polynomial
variable {J : Type}

structure Cost (J : Type) where
  run : (J → ℤ) → ℤ
  valid : ∃ p : MvPolynomial J ℤ, p.totalDegree ≤ 3 ∧ ∀ z, run z = MvPolynomial.eval z p

namespace Cost
open MvPolynomial

instance : CoeFun (Cost J) (fun _ => (J → ℤ) → ℤ) := ⟨run⟩

def const (c : ℤ) : Cost J where
  run _ := c
  valid := ⟨MvPolynomial.C c,by simp only [totalDegree_C,MvPolynomial.eval_C,forall_const,and_true]; decide⟩

def plus (f g : Cost J) : Cost J where
  run z := f z + g z
  valid := by
    obtain ⟨p,hp,ep⟩ := f.valid
    obtain ⟨q,hq,eq⟩ := g.valid
    exact ⟨p+q,(totalDegree_add _ _).trans (max_le hp hq),fun x => by
      simp only [ep,eq,MvPolynomial.eval_add]⟩

def mul (a : ℤ) (f : Cost J) : Cost J where
  run z := a * f z
  valid := by
    obtain ⟨p,hp,ep⟩ := f.valid
    exact ⟨MvPolynomial.C a*p,(totalDegree_mul _ _).trans (by simpa only [totalDegree_C,zero_add] using hp),
      fun x => by simp only [ep,MvPolynomial.eval_mul,MvPolynomial.eval_C]⟩

def monom (a : ℤ) (l : List J) (h : l.length ≤ 3) : Cost J where
  run z := a * (l.map z).prod
  valid := by
    have e (w : List J) : ∃ p : MvPolynomial J ℤ, p.totalDegree ≤ w.length ∧
        ∀ z, (w.map z).prod = MvPolynomial.eval z p := by
      induction w with
      | nil => exact ⟨1,by simp⟩
      | cons i w ih =>
        obtain ⟨p,hp,ep⟩ := ih
        refine ⟨MvPolynomial.X i * p,(totalDegree_mul _ _).trans ?_,fun z => ?_⟩
        · rw [totalDegree_X,List.length_cons]; omega
        simp [ep]
    obtain ⟨p,hp,ep⟩ := e l
    exact ⟨MvPolynomial.C a * p,(totalDegree_mul _ _).trans (by simpa only [totalDegree_C,zero_add] using hp.trans h),
      fun x => by simp only [ep,MvPolynomial.eval_mul,MvPolynomial.eval_C]⟩

instance : Add (Cost J) := ⟨plus⟩
instance : Sub (Cost J) := ⟨fun f g => f+mul (-1) g⟩
@[simp] theorem add_run (f g : Cost J) (z) : (f+g) z = f z+g z := rfl
@[simp] theorem sub_run (f g : Cost J) (z) : (f-g) z = f z-g z := by
  change f z + -1*g z = _
  ring
@[simp] theorem const_run (a : ℤ) (z : J → ℤ) : const a z = a := rfl

section Compose
variable (v : J → Curve) {D : ℕ}

def Fits (D : ℕ) (p : MvPolynomial J ℤ) :=
  Has (p.totalDegree*D) (fun x => MvPolynomial.eval (fun i => v i x) p)

theorem term_fits (hv : ∀ i, (v i).deg ≤ D) (m : J →₀ ℕ) (a : ℤ) :
    Fits v D (MvPolynomial.monomial m a) := by
  apply induction_on_monomial (motive := Fits v D)
  · intro b
    exact ⟨Polynomial.C b,by simp⟩
  intro p i ih
  by_cases h : p = 0
  · subst p
    exact ⟨0,by simp⟩
  obtain ⟨q,hq,eq⟩ := ih
  obtain ⟨r,hr,er⟩ := (v i).ok
  refine ⟨q*r,?_,fun x => ?_⟩
  · rw [totalDegree_mul_of_isDomain h (X_ne_zero i),totalDegree_X,add_mul,one_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add hq (hr.trans (hv i)))
  simp only [MvPolynomial.eval_mul,MvPolynomial.eval_X,Polynomial.eval_mul,eq,er]

theorem has_path (f : Cost J) (hv : ∀ i, (v i).deg ≤ D) :
    Has (3*D) (fun x => f (fun i => v i x)) := by
  classical
  obtain ⟨p,hp,ep⟩ := f.valid
  choose q hq eq using fun m => term_fits v hv m (p.coeff m)
  refine ⟨∑ m ∈ p.support, q m,?_,fun x => ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro m hm
    have low : (MvPolynomial.monomial m (p.coeff m)).totalDegree ≤ p.totalDegree :=
      (totalDegree_monomial_le _ _).trans
        (Finset.le_sup (f := fun u : J →₀ ℕ => u.sum fun _ => id) hm)
    exact (hq m).trans (Nat.mul_le_mul_right D (low.trans hp))
  · simp only [ep,eval_finsetSum,← eq]
    rw [← map_sum,← p.as_sum]

def path [Fintype J] (f : Cost J) : Curve :=
  ⟨fun x => f (fun i => v i x),3*Finset.univ.sup (fun i => (v i).deg),
    has_path v f fun i => Finset.le_sup (f := fun j => (v j).deg) (Finset.mem_univ i)⟩

end Compose
end Cost
end Squares.One.Search
