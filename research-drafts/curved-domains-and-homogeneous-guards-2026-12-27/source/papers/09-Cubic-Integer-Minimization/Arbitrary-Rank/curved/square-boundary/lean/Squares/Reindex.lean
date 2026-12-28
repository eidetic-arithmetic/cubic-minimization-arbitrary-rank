import Squares.Fixed

/-!
An integral parametrization of a subprogression through any one feasible
point. Constant terms remain integral because that point is feasible. All
other coefficients acquire the original denominator in the new step.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter

theorem clear_den {a D z : ℤ} (P : ℤ) {p : ℤ[X]} (h : D*z = eval a p) :
    ∃ q : ℤ[X], ∀ t : ℤ, D * eval t q = eval (a+P*D*t) p := by
  obtain ⟨r,hr⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := p)
  refine ⟨C z + C P * X * r.comp (C a + C (P*D)*X),fun t => ?_⟩
  have e := congrArg (eval (a+P*D*t)) hr
  simp only [eval_sub,eval_C,eval_X,eval_mul,← h] at e
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_comp]
  linarith only [e]

theorem Formula.Fits.reindex {I : Type} {F : Formula I} {a : ℤ} {z : I → ℤ}
    (h : F.Fits a z) (P : ℤ) :
    ∃ v : I → ℤ[X], ∀ t : ℤ, ∀ w, F.Fits (a+P*F.d*t) w → evalVec t v = w := by
  choose v hv using fun i => clear_den P (h i)
  refine ⟨v,fun t w hw => ?_⟩
  funext i
  exact mul_left_cancel₀ F.pos.ne' ((hv i t).trans (hw i).symm)

theorem progress_increases (a : ℤ) {s : ℤ} (hs : 0 < s) {p : ℤ → Prop}
    (h : ∀ᶠ x in atTop, p x) : ∀ᶠ t in atTop, p (a+s*t) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (N-a)] with t ht hna
  have := le_mul_of_one_le_left ht (show 1 ≤ s from hs)
  exact hN _ (by omega)

def Drops (p : ℤ[X]) := ∀ b, ∀ᶠ x in atTop, eval x p < b
def Rises (p : ℤ[X]) := ∀ b, ∀ᶠ x in atTop, b < eval x p

theorem poly_alternatives (p : ℤ[X]) :
    Drops p ∨ (∃ k, p = C k) ∨ Rises p := by
  by_cases hz : p.natDegree = 0
  · exact Or.inr (Or.inl ⟨_,eq_C_of_natDegree_eq_zero hz⟩)
  have nd : p ≠ 0 := by rintro rfl; simp at hz
  have rise {q : ℤ[X]} (d : q.natDegree ≠ 0) (h : 0 < q.leadingCoeff) : Rises q := by
    intro b
    have a : 0 < (q-C b).leadingCoeff := by
      rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree
        (show (C b).natDegree < q.natDegree by rw [natDegree_C]; omega))]
      exact h
    simpa only [eval_sub,eval_C,sub_pos] using eventually_pos a
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr nd) with hn|hp
  · have h : Rises (-p) := rise (by simpa) (by simpa)
    exact Or.inl fun b => by simpa only [eval_neg,neg_lt_neg_iff] using h (-b)
  exact Or.inr (Or.inr (rise hz hp))

end Squares.One
