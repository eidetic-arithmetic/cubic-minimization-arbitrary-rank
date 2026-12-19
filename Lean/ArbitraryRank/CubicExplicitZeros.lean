import CubicExplicitPair

/-! An effective short ratio in any zero sum. No nondegeneracy condition on the sum is needed. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Fintype (card)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]


theorem pair_of_small {x : ι → K} {c : ℕ} (hc : 2 ≤ card ι)
    (h : logHeight x ≤ c) : pair x c := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨i,j,e⟩ := Nontrivial.exists_pair_ne (α := ι)
  exact ⟨i,j,e,(ratio_bound x _ _).trans h⟩

theorem zero_step (A : EffectiveSubspace.Statement) {k b : ℕ} {T : Finset (FinitePlace K)}
    (ih : law K k) (h : Data K b) (hc : card ι ≤ k) (hb : card ι + 1 ≤ b) (ht : price T ≤ b)
    (x : Option ι → K) (hn : ∀ i, x i ≠ 0) (hu : ∀ i, UnitAt T (x i))
    (hs : ∑ i, x i = 0) : pair x (ratios (k+1) b) := by
  by_cases ht' : 2 ≤ card ι
  · suffices pair (x ∘ some) (ratios (k+1) b) from this.comp (Option.some_injective _)
    rcases zero_cut A h hb ht' ht x hn hs hu with hr|⟨y,hy,he,hh⟩
    · exact (pair_of_small ht' hr).mono (by rw [ratios];omega)
    exact relation_pair ih h hc (by omega) ht (fun _ => hn _) (fun _ => hu _) y hy he hh
  rw [Fintype.sum_option] at hs
  cases isEmpty_or_nonempty ι with
  | inl =>
    rw [Finset.sum_of_isEmpty,add_zero] at hs
    exact (hn _ hs).elim
  | inr e =>
    obtain ⟨i⟩ := e
    have he : ∑ i, x (some i) = x (some i) :=
      Finset.sum_eq_single i (fun j _ hj => (hj
        (Fintype.card_le_one_iff.mp (by omega) j i)).elim) (fun h' => (h' (Finset.mem_univ _)).elim)
    rw [he] at hs
    refine ⟨none,some i,by simp,?_⟩
    rw [eq_neg_of_add_eq_zero_left hs,neg_div,div_self (hn _),logHeight₁_neg,logHeight₁_one]
    exact Nat.cast_nonneg _

theorem zero_law (A : EffectiveSubspace.Statement) (K : Type) [Field K] [NumberField K] (k : ℕ) :
    law K k := by
  induction k with
  | zero =>
    intro ι _ _ b T h hc
    exact (not_lt_of_ge hc Fintype.card_pos).elim
  | succ k ih =>
    intro ι _ hι b T h hc hb ht x hn hu hs
    let i := Classical.arbitrary ι
    let e := Equiv.optionSubtypeNe i
    have he := Fintype.card_congr e
    rw [Fintype.card_option] at he
    apply pair.comp (f := e) _ e.injective
    apply zero_step A ih h (by omega) (by omega) ht _ (fun _ => hn _) (fun _ => hu _)
    exact (e.sum_comp x).trans hs

#print axioms zero_law
end CubicMin.Explicit
