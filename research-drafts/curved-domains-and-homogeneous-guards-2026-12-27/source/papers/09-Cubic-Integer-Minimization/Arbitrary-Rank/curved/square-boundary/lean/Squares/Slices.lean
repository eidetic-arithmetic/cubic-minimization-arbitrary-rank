import Squares.FreeDegree
import Squares.Sheet

/-!
Construct a polynomial quadratic problem for twice the value after an
arbitrary polynomial substitution in the base coordinates. Doubling removes
every denominator from symmetrizing and from the linear prices.
-/
noncomputable section
namespace Squares.One.Cubic
open Polynomial
variable {I : Type} [Fintype I]

def Slice (f : Objective I) (p q : ℤ[X]) : Prop :=
  ∃ (H : Matrix I I ℤ[X]) (b : I → ℤ[X]) (c : ℤ[X]),
    (∀ i j, H i j = H j i) ∧
    ∀ n v, cost H b 1 n v + eval n c = 2*f (eval n p) (eval n q) v

variable {f g : Objective I} {p q : ℤ[X]}

theorem Slice.add (h : Slice f p q) (k : Slice g p q) :
    Slice (fun x t v => f x t v + g x t v) p q := by
  obtain ⟨H,b,c,hs,he⟩ := h
  obtain ⟨G,u,d,gs,ge⟩ := k
  refine ⟨H+G,b+u,c+d,fun i j => by simp only [Matrix.add_apply,hs i j,gs i j],?_⟩
  intro n v
  simp only [mul_add,← he,← ge,eval_add,cost,Pi.add_apply,Matrix.add_apply,
    add_mul,Finset.sum_add_distrib]
  ring

theorem Core.slice (h : Core f) (p q : ℤ[X]) : Slice f p q := by
  classical
  induction h with
  | scalar a r s _ =>
    refine ⟨0,0,C 2 * (C a * p^r * q^s),fun _ _ => rfl,?_⟩
    intro n v
    simp [cost]
  | single a r s _ i =>
    let w := C a * p^r * q^s
    refine ⟨0,fun j => if i = j then w else 0,0,fun _ _ => rfl,?_⟩
    intro n v
    simp [cost,w,apply_ite (eval n),ite_mul]
  | double a r s _ i j =>
    let w := C a * p^r * q^s
    let G : I → I → ℤ[X] := fun k l => if i = k then (if j = l then w else 0) else 0
    refine ⟨Matrix.of (fun k l => G k l + G l k),0,0,fun k l => add_comm _ _,?_⟩
    intro n v
    simp [cost,G,w,add_mul,Finset.sum_add_distrib,apply_ite (eval n),ite_mul,
      Finset.sum_ite_irrel]
    ring
  | add _ _ ih ik => exact ih.add ik

def sheet (h : Core f) : Sheet I where
  val b v := 2*f b.1 b.2 v
  slice p q := by
    obtain ⟨H,b,c,hs,he⟩ := h.slice p q
    exact ⟨⟨H,b,c,1,hs,one_pos⟩,he⟩

end Squares.One.Cubic
