import CubicExplicitVanishing
import CubicExplicitUnion

/-! Normalize a short relation by one nonzero coefficient and discard its zero coefficients. This bounds the cost of the new finite places without a choice of integral representative. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Fintype (card)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]


def pair (x : ι → K) (a : ℕ) := ∃ i j : ι, i ≠ j ∧ logHeight₁ (x i / x j) ≤ a

omit [Fintype ι] in
theorem pair.mono {x : ι → K} {a b : ℕ} (h : pair x a) (hab : a ≤ b) : pair x b := by
  obtain ⟨i,j,e,hs⟩ := h
  exact ⟨i,j,e,hs.trans (Nat.cast_le.mpr hab)⟩

omit [Fintype ι] in
theorem pair.comp {κ : Type} {f : ι → κ} {x : κ → K} {a : ℕ}
    (h : pair (x ∘ f) a) (hf : Function.Injective f) : pair x a := by
  obtain ⟨i,j,e,hs⟩ := h
  exact ⟨f i,f j,hf.ne e,hs⟩

def extend (b : ℕ) := b + 2*b*cut b
def ratios : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, b => ratios k (extend b) + cut b

def law (K : Type) [Field K] [NumberField K] (k : ℕ) :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] {b : ℕ} {T : Finset (FinitePlace K)}, Data K b →
    card ι ≤ k → card ι ≤ b → price T ≤ b → ∀ x : ι → K, (∀ i, x i ≠ 0) →
    (∀ i, UnitAt T (x i)) → ∑ i, x i = 0 → pair x (ratios k b)

theorem extend_le (b : ℕ) : b ≤ extend b := Nat.le_add_right ..

theorem new_price {b : ℕ} {S T : Finset (FinitePlace K)} (ht : price T ≤ b)
    (hs : price S ≤ (2:ℝ)*b*cut b) : price (S ∪ T) ≤ extend b := by
  apply (price_union ..).trans
  rw [extend]
  push_cast
  rw [add_comm]
  exact add_le_add ht hs

theorem relation_pair {k b : ℕ} {T : Finset (FinitePlace K)}
    (ih : law K k) (h : Data K b) (hc : card ι ≤ k) (hb : card ι ≤ b) (ht : price T ≤ b)
    {x : ι → K} (hn : ∀ i, x i ≠ 0) (hu : ∀ i, UnitAt T (x i))
    (y : ι → K) (hy : y ≠ 0) (he : y ⬝ᵥ x = 0) (hh : logHeight y ≤ cut b) :
    pair x (ratios (k+1) b) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  change y j ≠ 0 at hj
  let J := {i : ι // y i ≠ 0}
  have : Nonempty J := ⟨⟨j,hj⟩⟩
  have hjc : card J ≤ card ι := Fintype.card_subtype_le _
  let a := fun i : J => y i.val / y j
  have hna (i : J) : a i ≠ 0 := div_ne_zero i.property hj
  have ha (i : J) : logHeight₁ (a i) ≤ cut b := (ratio_bound y _ _).trans hh
  obtain ⟨S,hs,hp⟩ := shared_limit a hna (hjc.trans hb) ha
  let z := fun i : J => a i * x i.val
  have hz (i : J) : z i ≠ 0 := mul_ne_zero (hna i) (hn _)
  have hzu (i : J) : UnitAt (S ∪ T) (z i) :=
    ((hs i).enlarge Finset.subset_union_left).mul ((hu _).enlarge Finset.subset_union_right)
  have hzs : ∑ i, z i = 0 := by
    apply Eq.trans (Fintype.sum_of_injective (fun i : J => i.val) Subtype.val_injective z
      (fun i => y i * x i / y j) ?_ ?_)
    · rw [← Finset.sum_div,← dotProduct,he,zero_div]
    · intro i hi
      have : y i = 0 := by_contra fun h' => hi ⟨⟨i,h'⟩,rfl⟩
      rw [this,zero_mul,zero_div]
    · intro i
      simp [z,a,div_mul_eq_mul_div]
  obtain ⟨i,t,hit,hr⟩ := ih (h.mono (extend_le _)) (hjc.trans hc)
    (hjc.trans (hb.trans (extend_le _))) (new_price ht hp) z hz hzu hzs
  refine ⟨i.val,t.val,Subtype.val_injective.ne hit,?_⟩
  have eq : x i.val / x t.val = (z i / z t) * (y t.val / y i.val) := by
    have hi := i.property
    have ht' := t.property
    have hn' := hn t.val
    unfold z a
    field_simp
  rw [eq,ratios,Nat.cast_add]
  exact (logHeight₁_mul_le ..).trans (add_le_add hr ((ratio_bound y _ _).trans hh))

#print axioms relation_pair
end CubicMin.Explicit
