import CubicProjection

/-! Fraction-free elimination. The same pivot works for the pair of
linear systems as long as the relation between their entries preserves
nonvanishing in one direction. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Module LinearMap Submodule
variable {ι κ : Type} [Fintype ι]

def nullity (A : MapV ι κ) : ℕ := finrank ℝ* (LinearMap.ker A)
theorem nullity_le (A : MapV ι κ) : nullity A ≤ Fintype.card ι :=
  (LinearMap.ker A).finrank_le.trans_eq (Module.finrank_pi (ι := ι) ℝ*)
theorem full_nullity (A : MapV ι κ) : Fintype.card ι ≤ nullity A ↔ A = 0 := by
  constructor
  · intro h
    apply ker_eq_top.mp
    exact eq_top_of_finrank_eq ((le_antisymm (nullity_le A) h).trans (Module.finrank_pi (ι := ι) ℝ*).symm)
  · intro h
    rw [nullity, ker_eq_top.mpr h, finrank_top, Module.finrank_pi]

namespace Elim

def entry (A : MapV ι κ) (i : κ) (j : ι) := A (unitV j) i
variable {A B : MapV ι κ} {i : κ} {j : ι} {x y : Space ι}

theorem expand (A : MapV ι κ) (i : κ) (x : Space ι) :
    A x i = ∑ j, x j * entry A i j :=
  Form.expand ((coord i).comp A) x

theorem exists_entry (h : A ≠ 0) : ∃ i j, entry A i j ≠ 0 := by
  by_contra! he
  apply h
  apply LinearMap.ext
  intro x
  funext i
  rw [expand]
  simp [he]

def step (A : MapV ι κ) (i : κ) (j : ι) : MapV ι κ :=
  (entry A i j) • A - ((coord i).comp A).smulRight (A (unitV j))

theorem eval (A : MapV ι κ) (i : κ) (j : ι) (x : Space ι) :
    step A i j x = (entry A i j) • A x - (A x i) • A (unitV j) := rfl

theorem step_entry (A : MapV ι κ) (i k : κ) (j l : ι) :
    entry (step A i j) k l = entry A i j * entry A k l - entry A i l * entry A k j := rfl

theorem step_zero (h : A x = 0) (i : κ) (j : ι) : step A i j x = 0 := by simp [eval,h]
theorem step_unit (A : MapV ι κ) (i : κ) (j : ι) : step A i j (unitV j) = 0 := by
  rw [eval,entry,sub_self]

theorem correct (hn : entry A i j ≠ 0) (hx : step A i j x = 0) :
    A (x - (A x i / entry A i j) • unitV j) = 0 := by
  rw [eval,sub_eq_zero] at hx
  rw [map_sub, map_smul, sub_eq_zero, div_eq_inv_mul, mul_smul, ← hx, inv_smul_smul₀ hn]

theorem step_ker (hn : entry A i j ≠ 0) :
    LinearMap.ker (step A i j) = LinearMap.ker A ⊔ ℝ* ∙ unitV j := by
  apply le_antisymm
  · intro x hx
    apply Submodule.mem_sup.mpr
    exact ⟨_, LinearMap.mem_ker.mpr (correct hn (LinearMap.mem_ker.mp hx)), _,
      Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,sub_add_cancel _ _⟩
  · apply sup_le
    · exact fun _ hx => LinearMap.mem_ker.mpr (step_zero (LinearMap.mem_ker.mp hx) _ _)
    · rw [Submodule.span_le,Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
      exact step_unit _ _ _

theorem step_dim (hn : entry A i j ≠ 0) : nullity (step A i j) = nullity A + 1 := by
  have hj : unitV j ∉ LinearMap.ker A := by
    intro h
    apply hn
    rw [entry,LinearMap.mem_ker.mp h];rfl
  have hne : unitV j ≠ 0 := fun he => hj (he ▸ (LinearMap.ker A).zero_mem)
  have hd := (Submodule.disjoint_span_singleton_of_notMem hj).eq_bot
  have he := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker A) (ℝ* ∙ unitV j)
  rw [hd,finrank_bot,add_zero,finrank_span_singleton hne] at he
  rw [nullity,step_ker hn]
  exact he

structure Relation (R : ℝ* → ℝ* → Prop) : Prop where
  pivot : ∀ ⦃x y⦄, R x y → x ≠ 0 → y ≠ 0
  mul : ∀ ⦃x y z t⦄, R x y → R z t → R (x*z) (y*t)
  sub : ∀ ⦃x y z t⦄, R x y → R z t → R (x-z) (y-t)

def Pair (R : ℝ* → ℝ* → Prop) (A B : MapV ι κ) : Prop :=
  ∀ i j, R (entry A i j) (entry B i j)

variable {R : ℝ* → ℝ* → Prop}
theorem Pair.step (h : Pair R A B) (hr : Relation R) (i : κ) (j : ι) :
    Pair R (Elim.step A i j) (Elim.step B i j) :=
  fun k l => hr.sub (hr.mul (h i j) (h k l)) (hr.mul (h i l) (h k j))

theorem compare {A B : MapV ι κ} (hr : Relation R) (h : Pair R A B) :
    nullity B ≤ nullity A := by
  by_cases h0 : A = 0
  · exact (nullity_le B).trans ((full_nullity A).mpr h0)
  obtain ⟨i,j,ha⟩ := exists_entry h0
  have hb := hr.pivot (h i j) ha
  have hc := compare hr (h.step hr i j)
  rw [step_dim ha,step_dim hb] at hc
  exact Nat.le_of_succ_le_succ hc
termination_by Fintype.card ι - nullity A
decreasing_by
  have he := nullity_le (step A i j)
  rw [step_dim ha] at he ⊢
  omega

end Elim
#print axioms Elim.compare
end CubicMin
