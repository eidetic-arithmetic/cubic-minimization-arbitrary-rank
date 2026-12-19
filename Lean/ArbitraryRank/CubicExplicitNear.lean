import CubicExplicitApply
import CubicExplicitPivot

/-! At a single infinite place replace a selected coordinate by the sum. Every other basis remains the coordinate basis. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical



open Fintype (card)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

def select (w : InfinitePlace K) (j : ι) (v : InfinitePlace K) :=
  pick (if w = v then some j else none)

theorem raw_near {x : ι → K} (hn : ∀ i, x i ≠ 0) (T : Finset (FinitePlace K))
    (hu : ∀ i, UnitAt T (x i)) (w : InfinitePlace K) (j : ι) :
    raw T marks (select w j) (fun _ => pick none) x = (w (∑ i, x i) / w (x j)) ^ w.mult := by
  have h (v : InfinitePlace K) :
      (∏ i, v (marks (select w j v i) ⬝ᵥ x))^v.mult =
        (∏ i, v (x i))^v.mult * (if v = w then (w (∑ i, x i) / w (x j))^w.mult else 1) := by
    by_cases e : w = v
    · subst v
      simp only [select,ite_true]
      exact (congrArg (fun t : ℝ => t^w.mult) (pick_some w.val x (hn j))).trans (mul_pow ..)
    rw [select,ite_eq_right e,ite_eq_right (Ne.symm e),mul_one]
    exact congrArg (fun t : ℝ => t^v.mult) (pick_none v.val x)
  rw [raw]
  have he (v : FinitePlace K) : ∏ i, v (marks (pick none i) ⬝ᵥ x) = ∏ i, v (x i) :=
    pick_none v.val x
  simp only [h,he,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  rw [mul_right_comm,unit_product T x hn hu,one_mul]

theorem near_cut (A : EffectiveSubspace.Statement) {b n : ℕ} (h : Data K b)
    (hc : card ι + 1 ≤ b) (h₂ : 2 ≤ card ι) (hb : n ≤ b) {T : Finset (FinitePlace K)}
    (ht : price T ≤ b) (x : ι → K) (hn : ∀ i, x i ≠ 0) (hu : ∀ i, UnitAt T (x i))
    (w : InfinitePlace K) (j : ι)
    (he : w (∑ i, x i) / w (x j) ≤ Real.exp (-(1/((n:ℝ)+1)) * logHeight x)) :
    logHeight x ≤ cut b ∨ ∃ y : ι → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ logHeight y ≤ cut b := by
  have hx : x ≠ 0 := fun e => hn j (congrFun e j)
  apply apply_bound A h hb (by omega) (by simpa using hc) h₂ marks
    (fun i => (marks_height i).trans_le (Nat.cast_nonneg _)) T ht (select w j)
    (fun _ => pick none) (fun v => marks_li _) (fun v _ => marks_li _) _ hx
  apply normalized T _ (on_units T hx hu).symm.le
  rw [raw_near hn T hu w j]
  have hh : Real.exp (-(1/((n:ℝ)+1)) * logHeight x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp;positivity) (logHeight_nonneg _))
  exact (pow_le_of_le_one (div_nonneg (w.val.nonneg _) (w.val.nonneg _))
    (he.trans hh) InfinitePlace.mult_ne_zero).trans he

#print axioms near_cut
end CubicMin.Explicit
