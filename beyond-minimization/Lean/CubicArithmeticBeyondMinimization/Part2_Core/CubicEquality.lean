import CubicArithmeticBeyondMinimization.Part2_Core.CubicDimension

/-!
# Equality for a block

If the form is indecomposable with zero radical, the largest
supports must belong to a single partition into thirds. We prove
that the number of distinct spaces in the family is then exactly
three and their projections exhibit an internal direct sum.
-/
set_option autoImplicit false

namespace CubicSupports
open Module

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {R : Family ι} {W : ι → Submodule K V} {P : ι → V →ₗ[K] V}
  {B : Tri K V} {x y z : V} {A D E : Set ι}

/-- The form has no nontrivial orthogonal direct sum decomposition. -/
def Indecomposable (B : Tri K V) : Prop :=
  ∀ X Y : Submodule K V, IsCompl X Y →
    (∀ x ∈ X, ∀ y ∈ Y, ∀ z, B x y z = 0) → X = ⊥ ∨ Y = ⊥

private theorem tri_zero_on_span {S T H : Set V}
    (h : ∀ x ∈ S, ∀ y ∈ T, ∀ z ∈ H, B x y z = 0) :
    ∀ x ∈ Submodule.span K S, ∀ y ∈ Submodule.span K T,
      ∀ z ∈ Submodule.span K H, B x y z = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ l r =>
    intro y hy z hz
    simp [l y hy z hz,r y hy z hz]
  | smul _ _ _ l =>
    intro y hy z hz
    simp [l y hy z hz]
  | mem v hv =>
    intro y hy
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ l r =>
      intro z hz
      simp [l z hz,r z hz]
    | smul _ _ _ l =>
      intro z hz
      simp [l z hz]
    | mem w hw =>
      intro z hz
      induction hz using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ l r => simp [l,r]
      | smul _ _ _ l => simp [l]
      | mem t ht => exact h v hv w hw t ht

variable [Finite ι]

namespace Configuration
variable (c : Configuration R W P B)
include c

theorem maximal_large (hx : x ∈ large W) : Maximal (· ∈ supports W) (supp W x) := by
  refine ⟨⟨x,hx.1,rfl⟩, ?_⟩
  rintro _ ⟨v,hv,rfl⟩ inc
  have a := hx.2
  have b := c.bound hv
  exact (Set.eq_of_subset_of_ncard_le inc (by omega)).ge

theorem large_supp_ne (hx : x ∈ large W) : (supp W x).Nonempty := by
  obtain ⟨i,_⟩ := c.nonempty
  let : Nonempty ι := ⟨i⟩
  have pos : 0 < Nat.card ι := Nat.card_pos
  have t := hx.2
  exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)

/-- Nonzero tensor entries among largest supports give partitions. -/
theorem entry (hx : x ∈ large W) (hy : y ∈ large W) (hz : z ∈ large W)
    (e : B x y z ≠ 0) : Parts R (supp W x) (supp W y) (supp W z) := by
  have d := c.separate e
  have d' := c.separate (show B y z x ≠ 0 from by rw [← c.cyclic]; exact e)
  have d'' := c.separate (show B z x y ≠ 0 from by rw [c.cyclic]; exact e)
  refine ⟨c.closed hx.1,c.closed hy.1,c.closed hz.1,c.large_supp_ne hx,
    c.large_supp_ne hy,c.large_supp_ne hz,d,d',d'',?_⟩
  have g : Disjoint (supp W x ∪ supp W y) (supp W z) :=
    disjoint_sup_left.mpr ⟨d''.symm,d'⟩
  have f : supp W x ∪ supp W y ∪ supp W z = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, Set.ncard_union_eq g, Set.ncard_union_eq d]
    have h₁ := hx.2
    have h₂ := hy.2
    have h₃ := hz.2
    omega
  intro i
  have hi : i ∈ supp W x ∪ supp W y ∪ supp W z := f.symm ▸ Set.mem_univ i
  exact or_assoc.mp hi

/-- A partition through a largest support accounts for a spanning set. -/
theorem one_partition (span : Submodule.span K (large W) = ⊤)
    (symm : ∀ u v w, B u v w = B v u w)
    (ind : Indecomposable B) (rad : ∀ v, (∀ w z, B v w z = 0) → v = 0)
    (hx : x ∈ large W) (p : Parts R (supp W x) D E) :
    Submodule.span K {v ∈ large W | supp W v = supp W x ∨ supp W v = D ∨ supp W v = E} = ⊤ := by
  let belongs := fun v => supp W v = supp W x ∨ supp W v = D ∨ supp W v = E
  let S := {v ∈ large W | belongs v}
  let T := {v ∈ large W | ¬ belongs v}
  let X := Submodule.span K S
  let Y := Submodule.span K T
  have cross : ∀ u ∈ S, ∀ v ∈ T, ∀ w ∈ large W, B u v w = 0 := by
    intro u hu v hv w hw
    by_contra e
    have parts := c.entry hu.1 hv.1 hw e
    apply hv.2
    rcases hu.2 with h | h | h
    · rw [h] at parts
      rcases parts.unique p with q | q
      · exact .inr (.inl q.1)
      · exact .inr (.inr q.1)
    · rw [h] at parts
      rcases parts.unique p.cycle with q | q
      · exact .inr (.inr q.1)
      · exact .inl q.1
    · rw [h] at parts
      rcases parts.unique p.cycle.cycle with q | q
      · exact .inl q.1
      · exact .inr (.inl q.1)
  have h : ∀ u ∈ X, ∀ v ∈ Y, ∀ w, B u v w = 0 :=
    fun u hu v hv w => tri_zero_on_span cross u hu v hv w (by rw [span]; trivial)
  have sum : X ⊔ Y = ⊤ := by
    apply top_le_iff.mp
    rw [← span]
    apply Submodule.span_le.mpr
    intro v hv
    by_cases b : belongs v
    · exact (show X ≤ X ⊔ Y from le_sup_left) (Submodule.subset_span ⟨hv,b⟩)
    · exact (show Y ≤ X ⊔ Y from le_sup_right) (Submodule.subset_span ⟨hv,b⟩)
  have sep : Disjoint X Y := by
    rw [disjoint_iff_inf_le]
    intro v hv
    apply rad
    intro w z
    have hw : w ∈ X ⊔ Y := by rw [sum]; trivial
    obtain ⟨u,hu,t,ht,rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add, LinearMap.add_apply, h v hv.1 t ht z, add_zero]
    rw [symm, h u hu v hv.2 z]
  rcases ind X Y ⟨sep,codisjoint_iff.mpr sum⟩ h with e | e
  · have inX : x ∈ X := Submodule.subset_span ⟨hx,.inl rfl⟩
    rw [e] at inX
    exact False.elim (hx.1 inX)
  · rw [e, sup_bot_eq] at sum
    exact sum

theorem identical_on_part (h : Submodule.span K
    {v ∈ large W | supp W v = A ∨ supp W v = D ∨ supp W v = E} = ⊤)
    (p : Parts R A D E) {i j : ι} (hi : i ∈ A) (hj : j ∈ A) :
    W i = W j := by
  have same : ∀ v, P i v = P j v := by
    intro v
    have s : v ∈ Submodule.span K
        {u ∈ large W | supp W u = A ∨ supp W u = D ∨ supp W u = E} := by rw [h]; trivial
    induction s using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ l r => simp [l,r]
    | smul _ _ _ l => simp [l]
    | mem u hu =>
      have m := c.maximal_large hu.1
      rcases hu.2 with e | e | e
      · exact ((c.retract i).fixes (show i ∈ supp W u from e.symm ▸ hi)).trans
          ((c.retract j).fixes (show j ∈ supp W u from e.symm ▸ hj)).symm
      · rw [c.kill m (show i ∉ supp W u from by rw [e]; exact Set.disjoint_left.mp p.ab hi),
          c.kill m (show j ∉ supp W u from by rw [e]; exact Set.disjoint_left.mp p.ab hj)]
      · rw [c.kill m (show i ∉ supp W u from by rw [e]; exact Set.disjoint_left.mp p.ca.symm hi),
          c.kill m (show j ∉ supp W u from by rw [e]; exact Set.disjoint_left.mp p.ca.symm hj)]
  ext v
  constructor
  · intro hv
    exact ((same v).symm.trans ((c.retract i).fixes hv)) ▸ (c.retract j).into v
  · intro hv
    exact ((same v).trans ((c.retract j).fixes hv)) ▸ (c.retract i).into v

theorem three_card (span : Submodule.span K (large W) = ⊤)
    (symm : ∀ u v w, B u v w = B v u w) (ind : Indecomposable B)
    (rad : ∀ v, (∀ w z, B v w z = 0) → v = 0)
    (distinct : Function.Injective W) : Nat.card ι = 3 := by
  have ne : (large W).Nonempty := by
    by_contra n
    rw [Set.not_nonempty_iff_eq_empty.mp n, Submodule.span_empty] at span
    obtain ⟨_,v,hv,_⟩ := c.nonempty
    exact hv (show v ∈ (⊥ : Submodule K V) from by rw [span]; trivial)
  obtain ⟨v,hv⟩ := ne
  obtain ⟨D,E,p⟩ := c.extend (c.maximal_large hv)
  have h := c.one_partition span symm ind rad hv p
  have sing : (supp W v).ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr
      (fun {_} hi {_} hj => distinct (c.identical_on_part h p hi hj))
  have pos := (Set.ncard_pos (Set.toFinite _)).mpr p.ne
  have m := p.thirds
  omega

theorem orthogonal (m : Nat.card ι = 3) {i j : ι} (h : i ≠ j)
    (hx : x ∈ W j) : P i x = 0 := by
  by_cases z : x = 0
  · rw [z, map_zero]
  by_contra ne
  have d := c.bound ne
  have t : (supp W (P i x)).Subsingleton :=
    Set.ncard_le_one_iff_subsingleton.mp (by omega)
  exact h (t ((c.retract i).into x) ((c.retract i).preserves j hx))

end Configuration

/-- The dimension bound and the full direct-sum conclusion at equality.
The last two conclusions exhibit coordinate projections for a direct sum
of three subspaces. The configuration's isotropy and cyclic symmetry
then force every term of B to use all three spaces. -/
theorem Configuration.three [Fintype ι] [FiniteDimensional K V]
    (c : Configuration R W P B) {d : ℕ} (dims : ∀ i, finrank K (W i) = d)
    (symm : ∀ u v w, B u v w = B v u w)
    (ind : Indecomposable B) (rad : ∀ v, (∀ w z, B v w z = 0) → v = 0)
    (distinct : Function.Injective W) :
    3*d ≤ finrank K V ∧ (3*d = finrank K V →
      Nat.card ι = 3 ∧ (∀ x, (∑ i, P i x) = x) ∧
      ∀ ⦃i j⦄, i ≠ j → ∀ ⦃x⦄, x ∈ W j → P i x = 0) := by
  obtain ⟨bound,sharp⟩ := c.dimension dims
  refine ⟨bound,fun eq => ?_⟩
  have span := sharp eq
  have m := c.three_card span symm ind rad distinct
  refine ⟨m,?_,fun _ _ h _ hx => c.orthogonal m h hx⟩
  intro v
  have t : v ∈ Submodule.span K (large W) := by rw [span]; trivial
  induction t using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ l r => simp [Finset.sum_add_distrib,l,r]
  | smul _ _ _ l => simp [← Finset.smul_sum,l]
  | mem a ha =>
    obtain ⟨i,hi⟩ := c.large_supp_ne ha
    rw [Finset.sum_eq_single i, (c.retract i).fixes (show a ∈ W i from hi)]
    · intro j _ h
      exact c.orthogonal m h hi
    · simp


end CubicSupports

