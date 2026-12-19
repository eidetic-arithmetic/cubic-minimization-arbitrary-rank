import CubicExplicitTrace

/-! Both alternatives of the quantitative theorem imply a bounded rational equation. In the low-height case use two coordinates. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Fintype (card)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]


theorem short_y {z : ι → ℤ} {y : ι → K} {d c : ℕ} (hd : finrank ℚ K ≤ d)
    (hy : y ≠ 0) (he : y ⬝ᵥ (fun i => (z i:K)) = 0) (hh : logHeight y ≤ c) :
    Short z (rowLimit d (card ι) c) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  change y j ≠ 0 at hj
  refine trace_row hd (x := fun i => y i / y j) (fun i => (ratio_bound y i j).trans hh)
    (j := j) (div_self hj) ?_
  unfold dotProduct at *
  simp only [div_mul_eq_mul_div,← Finset.sum_div,he,zero_div]

theorem short_x {z : ι → ℤ} {x : ι → K} {d c : ℕ} (hd : finrank ℚ K ≤ d)
    (h₂ : 2 ≤ card ι) (hx : x ≠ 0) (hz : x = (fun i => (z i:K))) (hh : logHeight x ≤ c) :
    Short z (rowLimit d (card ι) c) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  obtain ⟨i,hij⟩ := Fintype.exists_ne_of_one_lt_card h₂ j
  let y : ι → K := Pi.single i 1 - Pi.single j (x i / x j)
  have hi : y i = 1 := by simp [y,hij]
  refine trace_row hd (x := y) (fun k => ?_) hi ?_
  · by_cases e : k = i
    · rw [e,hi,logHeight₁_one]
      exact Nat.cast_nonneg _
    by_cases e' : k = j
    · subst k
      simpa [y,Pi.single_apply,hij.symm] using (ratio_bound x i j).trans hh
    simp [y,e,e']
  rw [← hz,show y = _ from rfl,sub_dotProduct,single_dotProduct,single_dotProduct,
    one_mul,div_mul_cancel₀ _ hj,sub_self]

#print axioms short_x
#print axioms short_y
end CubicMin.Explicit
