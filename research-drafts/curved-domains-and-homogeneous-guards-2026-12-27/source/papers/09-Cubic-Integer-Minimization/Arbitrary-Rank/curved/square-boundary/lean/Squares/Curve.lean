import Squares.Seek
import Mathlib.Logic.Equiv.List
import Mathlib.Algebra.Polynomial.Taylor

/-!
An executable integer polynomial carries an evaluator and a degree cap.
The backing Mathlib polynomial appears only in the correctness proof.
-/
namespace Squares.One.Search
open Polynomial

def Has (d : ℕ) (f : ℤ → ℤ) :=
  ∃ p : ℤ[X], p.natDegree ≤ d ∧ ∀ x, f x = eval x p

structure Curve where
  run : ℤ → ℤ
  deg : ℕ
  ok : Has deg run

namespace Curve
instance : CoeFun Curve (fun _ => ℤ → ℤ) := ⟨run⟩

def k (c : ℤ) : Curve := ⟨fun _ => c,0,C c,by simp⟩
def var : Curve := ⟨fun x => x,1,X,by simp⟩

noncomputable def ofPoly (p : ℤ[X]) : Curve :=
  ⟨fun x => eval x p,p.natDegree,p,le_rfl,fun _ => rfl⟩

def plus (a b : Curve) : Curve where
  run x := a x + b x
  deg := max a.deg b.deg
  ok := by
    obtain ⟨p,hp,ep⟩ := a.ok
    obtain ⟨q,hq,eq⟩ := b.ok
    exact ⟨p+q,(natDegree_add_le p q).trans (max_le_max hp hq),fun x => by simp only [ep,eq,eval_add]⟩

def minus (a : Curve) : Curve where
  run x := -(a x)
  deg := a.deg
  ok := by
    obtain ⟨p,hp,ep⟩ := a.ok
    exact ⟨-p,by simpa using hp,fun x => by simp only [ep,eval_neg]⟩

def prod (a b : Curve) : Curve where
  run x := a x * b x
  deg := a.deg + b.deg
  ok := by
    obtain ⟨p,hp,ep⟩ := a.ok
    obtain ⟨q,hq,eq⟩ := b.ok
    exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun x => by simp only [ep,eq,eval_mul]⟩

def subst (a b : Curve) : Curve where
  run x := a (b x)
  deg := a.deg * b.deg
  ok := by
    obtain ⟨p,hp,ep⟩ := a.ok
    obtain ⟨q,hq,eq⟩ := b.ok
    exact ⟨p.comp q,natDegree_comp_le.trans (Nat.mul_le_mul hp hq),
      fun x => by simp only [ep,eq,eval_comp]⟩

def total {I : Type} [Fintype I] (a : I → Curve) : Curve where
  run x := ∑ i, a i x
  deg := Finset.univ.sup (fun i => (a i).deg)
  ok := by
    unfold Has
    choose p hp ep using fun i => (a i).ok
    exact ⟨∑ i, p i, natDegree_sum_le_of_forall_le _ _
      (fun i hi => (hp i).trans (Finset.le_sup (f := fun j => (a j).deg) hi)),
      fun x => by simp only [eval_finsetSum,ep]⟩

instance : Add Curve := ⟨plus⟩
instance : Neg Curve := ⟨minus⟩
instance : Mul Curve := ⟨prod⟩
instance : Sub Curve := ⟨fun a b => a + -b⟩

@[simp] theorem k_run (c x : ℤ) : k c x = c := rfl
@[simp] theorem var_run (x : ℤ) : var x = x := rfl
@[simp] theorem ofPoly_run (p : ℤ[X]) (x : ℤ) : ofPoly p x = eval x p := rfl
@[simp] theorem plus_run (a b : Curve) (x : ℤ) : (a+b) x = a x+b x := rfl
@[simp] theorem minus_run (a : Curve) (x : ℤ) : (-a) x = -(a x) := rfl
@[simp] theorem prod_run (a b : Curve) (x : ℤ) : (a*b) x = a x*b x := rfl
@[simp] theorem sub_run (a b : Curve) (x : ℤ) : (a-b) x = a x-b x := sub_eq_add_neg _ _ |>.symm
@[simp] theorem subst_run (a b : Curve) (x : ℤ) : (a.subst b) x = a (b x) := rfl
@[simp] theorem total_run {I : Type} [Fintype I] (a : I → Curve) (x : ℤ) :
    total a x = ∑ i, a i x := rfl

def coeffs (d : ℕ) (l : List ℤ) : Curve where
  run x := ∑ j ∈ Finset.range (d+1), l.getD j 0 * x^j
  deg := d
  ok := by
    refine ⟨∑ j ∈ Finset.range (d+1), C (l.getD j 0) * (X:ℤ[X])^j,?_,?_⟩
    · apply natDegree_sum_le_of_forall_le
      intro i hi
      exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    intro x
    simp only [eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C]

def book : Supply Curve :=
  (Supply.coded (ℕ × List ℤ)).map (fun z => coeffs z.1 z.2) (by
    rintro ⟨f,d,p,hp,ep⟩
    let l := List.ofFn (fun j : Fin (d+1) => p.coeff j.val)
    have h : (coeffs d l).run = f := by
      funext x
      rw [ep,eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
      change (∑ j ∈ Finset.range (d+1), l.getD j 0 * x^j) = _
      refine Finset.sum_congr rfl ?_
      intro j hj
      have h' := Finset.mem_range.mp hj
      simp only [l,List.getD_eq_getElem?_getD,List.getElem?_ofFn,h',↓reduceDIte]
      rfl
    exact ⟨(d,l),by change coeffs d l = _; cases h; rfl⟩)

end Curve
end Squares.One.Search
