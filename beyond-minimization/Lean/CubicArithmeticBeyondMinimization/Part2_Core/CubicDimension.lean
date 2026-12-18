import CubicArithmeticBeyondMinimization.Part2_Core.CubicGeometry

/-!
# Dimension count for spaces with compatible retractions

The retractions need not commute. Each step splits one subspace U
and equips both smaller spaces with new retractions. The equality
case gives generators, which is enough for the indecomposable case.
-/

set_option autoImplicit false

namespace CubicSupports
open Module

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {W : ι → Submodule K V} {P : ι → V →ₗ[K] V}
  {U X : Submodule K V} {Q T : V →ₗ[K] V}

namespace Retracts

theorem split (r : Retracts W U Q) {i : ι} (p : Retracts W (W i) T) :
    Retracts W (U ⊓ W i) (Q.comp T) := by
  refine ⟨fun v => ⟨r.into _,r.preserves i (p.into v)⟩, ?_, ?_⟩
  · intro v hv
    rw [LinearMap.comp_apply, p.fixes hv.2, r.fixes hv.1]
  · intro j x hx
    exact r.preserves j (p.preserves j hx)

theorem complement (r : Retracts W U Q) (t : Retracts W X T) (h : X ≤ U) :
    Retracts W (U ⊓ LinearMap.ker T) (Q - T.comp Q) := by
  refine ⟨fun v => ⟨U.sub_mem (r.into _) (h (t.into _)),?_⟩, ?_, ?_⟩
  · apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
      t.fixes (t.into _), sub_self]
  · intro v hv
    rw [LinearMap.sub_apply, LinearMap.comp_apply, r.fixes hv.1, LinearMap.mem_ker.mp hv.2,
      sub_zero]
  · intro j v hv
    exact (W j).sub_mem (r.preserves j hv) (t.preserves j (r.preserves j hv))

theorem sep (t : Retracts W X T) : Disjoint X (U ⊓ LinearMap.ker T) := by
  rw [disjoint_iff_inf_le]
  intro x hx
  exact ((t.fixes hx.1).symm.trans (LinearMap.mem_ker.mp hx.2.2))

theorem decompose (t : Retracts W X T) (h : X ≤ U) :
    X ⊔ (U ⊓ LinearMap.ker T) = U := by
  refine le_antisymm (sup_le h inf_le_left) ?_
  intro v hv
  exact Submodule.mem_sup.mpr ⟨T v,t.into _,v - T v,
    ⟨U.sub_mem hv (h (t.into _)),LinearMap.mem_ker.mpr
      (by rw [map_sub, t.fixes (t.into _), sub_self])⟩,add_sub_cancel _ _⟩

theorem distribute (t : Retracts W X T) (h : X ≤ U) (j : ι) :
    (X ⊓ W j) ⊔ ((U ⊓ LinearMap.ker T) ⊓ W j) = U ⊓ W j := by
  refine le_antisymm (sup_le (inf_le_inf_right _ h) (inf_le_inf_right _ inf_le_left)) ?_
  intro v hv
  exact Submodule.mem_sup.mpr ⟨T v,⟨t.into _,t.preserves j hv.2⟩,v - T v,
    ⟨⟨U.sub_mem hv.1 (h (t.into _)),LinearMap.mem_ker.mpr
      (by rw [map_sub, t.fixes (t.into _), sub_self])⟩,
      (W j).sub_mem hv.2 (t.preserves j hv.2)⟩,add_sub_cancel _ _⟩

end Retracts

variable [FiniteDimensional K V]

private theorem add_rank {X Y U : Submodule K V} (d : Disjoint X Y) (h : X ⊔ Y = U) :
    finrank K X + finrank K Y = finrank K U := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, h, d.eq_bot, finrank_bot, add_zero]

/-- Vectors attaining the upper bound on the support size. -/
def large (W : ι → Submodule K V) : Set V :=
  {x | x ≠ 0 ∧ 3 * (supp W x).ncard = Nat.card ι}

variable [Fintype ι]

noncomputable def total (W : ι → Submodule K V) (U : Submodule K V) : ℕ :=
  ∑ i, finrank K (U ⊓ W i : Submodule K V)

theorem split_total (t : Retracts W X T) (h : X ≤ U) :
    total W X + total W (U ⊓ LinearMap.ker T) = total W U := by
  unfold total
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact add_rank ((t.sep (U := U)).mono inf_le_left inf_le_left) (t.distribute h j)

omit [FiniteDimensional K V] in
private theorem atomic_total (h : ∀ i, U ⊓ W i = ⊥ ∨ U ⊓ W i = U)
    {x : V} (hx : x ∈ U) (ne : x ≠ 0) :
    total W U = (supp W x).ncard * finrank K U := by
  classical
  have e (i : ι) : finrank K (U ⊓ W i : Submodule K V) =
      if i ∈ supp W x then finrank K U else 0 := by
    rcases h i with hi | hi
    · have n : i ∉ supp W x := fun hh =>
        ne (show x ∈ (⊥ : Submodule K V) from hi ▸ (show x ∈ U ⊓ W i from ⟨hx,hh⟩))
      rw [hi, finrank_bot, ite_eq_right n]
    · have y : x ∈ U ⊓ W i := hi.symm ▸ hx
      rw [hi, ite_eq_left (show i ∈ supp W x from y.2)]
  unfold total
  simp_rw [e]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
  congr 1
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext i
  simp

/-- A bound with equality information for arbitrary subspaces admitting
a retraction that preserves the given family. -/
theorem retract_count {U : Submodule K V} {Q : V →ₗ[K] V} (p : ∀ i, Retracts W (W i) (P i))
    (bound : ∀ x : V, x ≠ 0 → 3 * (supp W x).ncard ≤ Nat.card ι)
    (r : Retracts W U Q) :
    3 * total W U ≤ Nat.card ι * finrank K U ∧
    (3 * total W U = Nat.card ι * finrank K U → U ≤ Submodule.span K (large W)) := by
  classical
  by_cases atom : ∀ i, U ⊓ W i = ⊥ ∨ U ⊓ W i = U
  · by_cases z : U = ⊥
    · subst U
      simp [total]
    obtain ⟨x,hx,ne⟩ := U.ne_bot_iff.mp z
    refine ⟨?_,?_⟩
    · rw [atomic_total atom hx ne, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (bound _ ne)
    · intro e y hy
      by_cases yn : y = 0
      · rw [yn]
        exact Submodule.zero_mem _
      apply Submodule.subset_span
      rw [atomic_total atom hy yn, ← mul_assoc] at e
      exact ⟨yn,Nat.eq_of_mul_eq_mul_right
        (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp z)) e⟩
  push Not at atom
  obtain ⟨i,ne,proper⟩ := atom
  let X := U ⊓ W i
  let T := Q.comp (P i)
  let Y := U ⊓ LinearMap.ker T
  have t : Retracts W X T := r.split (p i)
  have q : Retracts W Y (Q - T.comp Q) := r.complement t inf_le_left
  have xlt : X < U := lt_of_le_of_ne inf_le_left proper
  have ylt : Y < U := by
    apply lt_of_le_of_ne inf_le_left
    intro eq
    have e : Y = U := eq
    have l : X ≤ Y := xlt.le.trans e.ge
    exact ne ((inf_eq_left.mpr l).symm.trans (t.sep (U := U)).eq_bot)
  have hx := Submodule.finrank_lt_finrank_of_lt xlt
  have hy := Submodule.finrank_lt_finrank_of_lt ylt
  obtain ⟨bx,ex⟩ := retract_count p bound t
  obtain ⟨by',ey⟩ := retract_count p bound q
  have both : X ⊔ Y = U := t.decompose inf_le_left
  have n : finrank K X + finrank K Y = finrank K U := add_rank (t.sep (U := U)) both
  have m : total W X + total W Y = total W U := split_total t inf_le_left
  rw [← n, ← m, mul_add, mul_add]
  exact ⟨Nat.add_le_add bx by', fun e =>
    both ▸ sup_le (ex (by omega)) (ey (by omega))⟩
termination_by finrank K U
decreasing_by all_goals assumption

/-- Equal-dimensional singular spaces occupy at most a third of V.
In equality the vectors with largest supports span. -/
theorem Configuration.dimension {R : Family ι} {B : Tri K V}
    (c : Configuration R W P B) {d : ℕ} (dims : ∀ i, finrank K (W i) = d) :
    3 * d ≤ finrank K V ∧
    (3 * d = finrank K V → Submodule.span K (large W) = ⊤) := by
  obtain ⟨i,_⟩ := c.nonempty
  let : Nonempty ι := ⟨i⟩
  have pos : 0 < Nat.card ι := Nat.card_pos
  have top : Retracts W ⊤ LinearMap.id := ⟨fun _ => trivial,fun _ _ => rfl,fun _ _ h => h⟩
  obtain ⟨b,e⟩ := retract_count c.retract (fun _ h => c.bound h) top
  have m : 3 * total W ⊤ = Nat.card ι * (3*d) := by
    have all (j : ι) : finrank K (⊤ ⊓ W j : Submodule K V) = d := by
      rw [top_inf_eq]
      exact dims j
    simp only [total,all,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      Nat.card_eq_fintype_card]
    rw [mul_left_comm]
  rw [m,finrank_top] at b e
  exact ⟨Nat.le_of_mul_le_mul_left b pos, fun h => top_le_iff.mp (e (by rw [h]))⟩


end CubicSupports

