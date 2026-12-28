import Squares.CurveDegree
import Squares.WeightedPolynomial

/-!
The right inverse is a polynomial identity over ℤ, and every integral
specialization belongs to the original lattice. The forward direction
places the curve on any specified subset containing the distinguished lift.
-/
noncomputable section
namespace Squares.One
open Polynomial

variable {I J : Type} {d e : ℕ}

def SectionOn (D : Set (I → ℤ)) (P : MvPolynomial (Joint I d) ℤ) : Prop :=
  ∃ w : Joint I d → ℤ[X], (∀ y, Joint.base (evalVec y w) ∈ D) ∧
    MvPolynomial.eval₂Hom (Int.castRingHom ℤ[X]) w P = Polynomial.X

theorem identity_eval (P : MvPolynomial J ℤ) (w : J → ℤ[X]) (y : ℤ) :
    eval y (MvPolynomial.eval₂Hom (Int.castRingHom ℤ[X]) w P) =
      MvPolynomial.eval (evalVec y w) P := by
  induction P using MvPolynomial.induction_on with
  | C => simp
  | add _ _ h k => simp only [map_add,eval_add,h,k]
  | mul_X _ _ h => simp only [map_mul,eval_mul,h]; simp [evalVec]

theorem SectionOn.hits {D : Set (I → ℤ)} {P : MvPolynomial (Joint I d) ℤ}
    (h : SectionOn D P) (y : ℤ) : ∃ z, Joint.base z ∈ D ∧ MvPolynomial.eval z P = y := by
  obtain ⟨w,hD,he⟩ := h
  exact ⟨_,hD y,by rw [← identity_eval,he,eval_X]⟩

namespace Readings
variable [Fintype I] {D : Set (I → ℤ)} (S : Readings D) {B : Circuit d e}
    {n : ℤ} {P : MvPolynomial (Joint I d) ℤ}

theorem right_inverse (hd : 2 ≤ d) (h0 : B.ZeroStart) (hn : B.Accepts n)
    (he : ∀ z, MvPolynomial.eval z P = S.value B n z) :
    ∃ w : Joint I d → ℤ[X], (∀ y, ∃ x m, Joint.base (evalVec y w) = S.L.atPair x m) ∧
      MvPolynomial.eval₂Hom (Int.castRingHom ℤ[X]) w P = Polynomial.X ∧
      (∀ i, (w i).natDegree ≤ 3*d) ∧ (w (peak I d)).natDegree = 3*d := by
  obtain ⟨a,ha,hx⟩ := h0 n hn
  let t := C (Squares.cost e 6 a) - Polynomial.X
  have ht : t.natDegree = 1 := by
    rw [show t = _ from rfl,natDegree_sub_eq_right_of_natDegree_lt, natDegree_X]
    rw [natDegree_C,natDegree_X]
    decide
  refine ⟨S.curve t a,fun y => ?_,?_,S.curve_degree hd t ht a⟩
  · rw [curve_eval]
    exact ⟨_,_,rfl⟩
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro y _
  change eval y _ = eval y Polynomial.X
  rw [identity_eval,he,curve_eval,S.solution_value B n ha hx]
  simp [t,padCost]

theorem section_iff (hd : 2 ≤ d) (h0 : B.ZeroStart)
    (he : ∀ z, MvPolynomial.eval z P = S.value B n z)
    {U : Set (I → ℤ)} (hsub : U ⊆ D) (hu : ∀ x m, S.L.atPair x m ∈ U) :
    SectionOn U P ↔ B.Accepts n := by
  constructor
  · intro h
    obtain ⟨z,hz,hv⟩ := h.hits (-1)
    rw [he] at hv
    by_contra hn
    exact (show ¬ (0 : ℤ) ≤ -1 by decide) (hv ▸ (S.bounds hd hn (z := z) (hsub hz)).2.1)
  intro hn
  obtain ⟨w,hw,hp,_⟩ := S.right_inverse hd h0 hn he
  refine ⟨w,fun y => ?_,hp⟩
  obtain ⟨x,m,eq⟩ := hw y
  exact eq.symm ▸ hu x m

end Readings
end Squares.One
