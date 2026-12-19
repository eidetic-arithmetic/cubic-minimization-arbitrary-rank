import CubicExplicitZeros
import CubicExplicitNear

/-! Merge two summands of bounded ratio. The new sum remains free of vanishing subsums. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
variable {K : Type} [Field K] {ι : Type}


def Live (x : ι → K) := ∀ s : Finset ι, s.Nonempty → ∑ i ∈ s, x i ≠ 0

variable {x : ι → K}

theorem Live.nz (h : Live x) (i) : x i ≠ 0 := by
  simpa using h {i} (Finset.singleton_nonempty _)

theorem Live.total [Fintype ι] [Nonempty ι] (h : Live x) : ∑ i, x i ≠ 0 :=
  h _ Finset.univ_nonempty

def merge (x : ι → K) (i : ι) (j : {t // t ≠ i}) (k : {t // t ≠ i}) :=
  (if k = j then x i else 0) + x k.val

theorem merge_sub (x : ι → K) (i : ι) (j : {t // t ≠ i}) (s : Finset {t // t ≠ i}) :
    ∑ k ∈ s, merge x i j k =
      ∑ k ∈ (if j ∈ s then insert i (s.image Subtype.val) else s.image Subtype.val), x k := by
  have hi : i ∉ s.image Subtype.val := by
    rintro he
    obtain ⟨k,-,hk⟩ := Finset.mem_image.mp he
    exact k.property hk
  unfold merge
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq']
  split
  · rw [Finset.sum_insert hi,Finset.sum_image Subtype.val_injective.injOn]
  · rw [zero_add,Finset.sum_image Subtype.val_injective.injOn]

theorem Live.merge_ok (h : Live x) (i : ι) (j : {t // t ≠ i}) : Live (merge x i j) := by
  intro s hs
  rw [merge_sub]
  apply h
  split
  · exact Finset.insert_nonempty ..
  exact hs.image _

theorem merge_total [Fintype ι] (x : ι → K) (i : ι) (j : {t // t ≠ i}) :
    ∑ k, merge x i j k = ∑ k, x k := by
  rw [merge_sub,ite_eq_left (Finset.mem_univ _)]
  congr 1
  ext a
  by_cases e : a = i
  · simp [e]
  exact iff_of_true (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨⟨a,e⟩,Finset.mem_univ _,rfl⟩)) (Finset.mem_univ _)

theorem factor_sum (h : Live x) (i : ι) (j : {t // t ≠ i}) :
    merge x i j j = (x i / x j.val + 1) * x j.val := by
  rw [merge,ite_eq_left rfl,add_mul,one_mul,div_mul_cancel₀ _ (h.nz _)]

theorem factor_ne (h : Live x) (i : ι) (j : {t // t ≠ i}) : x i / x j.val + 1 ≠ 0 := by
  have hn := (h.merge_ok i j).nz j
  rw [factor_sum h] at hn
  exact left_ne_zero_of_mul hn

theorem pair.exchange [NumberField K] {c : ℕ} (h : pair x c) (k : ι) :
    ∃ (i : ι) (j : {t // t ≠ i}), k ≠ i ∧ logHeight₁ (x i / x j.val) ≤ c := by
  obtain ⟨i,j,he,hr⟩ := h
  by_cases e : k = i
  · refine ⟨j,⟨i,he⟩,e ▸ he,?_⟩
    dsimp only
    rw [← inv_div,logHeight₁_inv]
    exact hr
  exact ⟨i,⟨j,he.symm⟩,e,hr⟩

#print axioms Live.merge_ok
#print axioms merge_total
end CubicMin.Explicit
