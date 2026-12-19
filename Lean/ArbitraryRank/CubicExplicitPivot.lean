import CubicExplicitProduct
import CubicExplicitHeights

/-! Use the coordinate rows and one sum. The omitted row can change at every place. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical



open Fintype (card)
variable {K : Type} [Field K] {ι : Type} [Fintype ι]

def marks : Option ι → ι → K
  | none => fun _ => 1
  | some i => fun j => if i = j then 1 else 0

def pick (j : Option ι) (i : ι) : Option ι := if j = some i then none else some i

@[simp] theorem marks_none (x : ι → K) : marks none ⬝ᵥ x = ∑ i, x i := by
  simp [marks,dotProduct]

@[simp] theorem marks_some (x : ι → K) (i) : marks (some i) ⬝ᵥ x = x i := by
  simp [marks,dotProduct]

theorem marks_height [NumberField K] (j : Option ι) :
    ∑ i : ι, logHeight₁ (marks j i : K) = 0 := by
  cases j with
  | none => simp [marks]
  | some j =>
    exact Finset.sum_eq_zero fun i _ => by by_cases h : j = i <;> simp [marks,h]

theorem marks_li (j : Option ι) : LinearIndependent K ((marks (K := K)) ∘ pick j) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h (i : ι) : ∑ k, a k * (if j = some k then 1 else if k = i then 1 else 0) = 0 := by
    have e := congrFun ha i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      Pi.zero_apply] at e
    apply Eq.trans _ e
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : j = some k <;> simp [pick,h,marks]
  cases j with
  | none => simpa using h
  | some j =>
    have hj : a j = 0 := by
      have aux (k : ι) : a k * (if some j = some k then 1 else if k = j then 1 else 0) =
          if k = j then a k else 0 := by
        by_cases e : j = k
        · subst k; simp
        simp [e,Ne.symm e]
      simpa only [aux,Fintype.sum_ite_eq'] using h j
    intro i
    have aux (k : ι) : a k * (if some j = some k then 1 else if k = i then 1 else 0) =
        if k = i then a k else 0 := by
      by_cases e : j = k
      · subst k
        simp [hj]
      simp [e]
    simpa only [aux,Fintype.sum_ite_eq'] using h i

theorem pick_none (v : AbsoluteValue K ℝ) (x : ι → K) :
    ∏ i, v (marks (pick none i) ⬝ᵥ x) = ∏ i, v (x i) := by simp [pick]

theorem pick_some (v : AbsoluteValue K ℝ) (x : ι → K) {j} (hj : x j ≠ 0) :
    ∏ i, v (marks (pick (some j) i) ⬝ᵥ x) =
      (∏ i, v (x i)) * (v (∑ i, x i) / v (x j)) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul Finset.univ (fun i => v (x i)) (Finset.mem_univ j),mul_assoc,
    mul_div_cancel₀ _ ((map_ne_zero v).mpr hj)]
  simp only [pick,ite_true,marks_none]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1.symm]

theorem pivot_max (v : AbsoluteValue K ℝ) (x : Option ι → K) :
    ∃ i, normAt v x = v (x i) := by
  obtain ⟨j,-,hj⟩ := Finset.univ.exists_max_image (fun i => v (x i)) Finset.univ_nonempty
  exact ⟨j,le_antisymm (ciSup_le fun i => hj i (Finset.mem_univ _))
    (le_ciSup (Finite.bddAbove_range (fun i => v (x i))) j)⟩

theorem omit_max (v : AbsoluteValue K ℝ) (x : Option ι → K)
    (hn : ∀ i, x i ≠ 0) (hs : ∑ i, x i = 0) {j} (h : normAt v x = v (x j)) :
    ∏ i, v (marks (pick j i) ⬝ᵥ (x ∘ some)) = (∏ i, v (x i)) / normAt v x := by
  rw [h,Fintype.prod_option]
  cases j with
  | none => rw [pick_none,mul_div_cancel_left₀ _ ((map_ne_zero v).mpr (hn none))];rfl
  | some j =>
    have he : ∑ i, (x ∘ some) i = -x none :=
      eq_neg_of_add_eq_zero_right ((Fintype.sum_option _).symm.trans hs)
    rw [pick_some v (x ∘ some) (j := j) (hn (some j)),he,v.map_neg,mul_comm (v (x none)),mul_div_assoc]
    rfl

#print axioms marks_li
#print axioms omit_max
end CubicMin.Explicit
