import Squares.Pivot

/-!
Interchanging the tail quantifier and the universal vector test. If
semidefiniteness fails arbitrarily late, one polynomial vector is a
strictly negative direction on every sufficiently late fibre.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter

variable {I K : Type} [Fintype I] [Fintype K]

theorem Pointwise.transform {H : Matrix K K ℤ[X]} (h : Pointwise H)
    (v : I → K → ℤ[X]) : Pointwise (gram H v) := by
  intro a
  simpa only [gram_value] using h (combination v a)

theorem PositiveTail.at_vector {H : Matrix K K ℤ[X]} (h : PositiveTail H) :
    ∀ᶠ x in atTop, ∀ v : K → ℤ[X], 0 ≤ eval x (pair H v v) := by
  apply h.mono
  intro x hx v
  simp only [pair,eval_finsetSum,eval_mul]
  exact hx (evalVec x v)

theorem schur_pos [DecidableEq I] {H : Matrix I I ℤ[X]}
    (hs : ∀ i j, H i j = H j i) (i : I) (h : ∀ᶠ x in atTop, 0 < eval x (H i i))
    (g : PositiveTail (gram H (cut i (directions H i)))) :
    PositiveTail H := by
  filter_upwards [h,g.at_vector] with x hp hg
  intro z
  have e := congrArg (eval x) (schur hs i (embed z))
  simp only [eval_add,eval_mul,eval_pow] at e
  have r := add_nonneg (hg (cut i (embed z))) (mul_nonneg hp.le
    (sq_nonneg (eval x (pair H (axes i) (embed z)))))
  rw [← e] at r
  simpa only [pair,embed,eval_finsetSum,eval_mul,eval_C]
    using nonneg_of_mul_nonneg_right r (pow_pos hp 2)

theorem Pointwise.uniform {I : Type} [Fintype I] {H : Matrix I I ℤ[X]}
    (hs : ∀ i j, H i j = H j i) (h : Pointwise H) : PositiveTail H := by
  classical
  by_cases allzero : ∀ i, H i i = 0
  · have hz (i j) : H i j = 0 := by
      rw [← axes_value H i j]
      exact h.radical hs ((axes_value H i i).trans (allzero i)) _
    exact Eventually.of_forall fun x z => by simp [hz]
  push Not at allzero
  obtain ⟨i,hi⟩ := allzero
  have nd : ∀ᶠ x in atTop, 0 ≤ eval x (H i i) := by
    simpa only [axes_value] using h (axes i)
  exact schur_pos hs i (eventually_pos (leading_pos hi nd))
    (Pointwise.uniform (gram_symmetric hs _) (h.transform (cut i (directions H i))))
termination_by Fintype.card I
decreasing_by
  classical
  exact Fintype.card_subtype_lt (x := i) (by simp)

theorem negative_vector {H : Matrix K K ℤ[X]} (hs : ∀ i j, H i j = H j i)
    (h : ¬ PositiveTail H) :
    ∃ v : K → ℤ[X], ∀ᶠ x in atTop, eval x (pair H v v) < 0 := by
  have hn : ¬Pointwise H := fun hp => h (hp.uniform hs)
  unfold Pointwise at hn
  push Not at hn
  obtain ⟨v,hv⟩ := hn
  obtain ⟨t,ht⟩ := eventually_negative (pair H v v)
  refine ⟨v,?_⟩
  have h1 : t = true := by
    by_contra h0
    apply hv
    exact ht.mono fun x hx => fun hy => h0 (hx.mp hy)
  exact ht.mono fun _ hx => hx.mpr h1

end Squares.One
