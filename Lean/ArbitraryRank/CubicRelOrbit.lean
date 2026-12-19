import CubicRelEquation
import CubicRelNorm

/-! An expression in n roots of a common polynomial has at most deg^n distinct conjugates. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois
open Polynomial


variable {d : ℕ} {f : ℕ → ℤ} {z : K}

theorem orbit_bound (h : aeval z (relationPoly d f) = 0) :
    (orbit z).card ≤ d+1 := by
  let p := relationPoly d f
  have hs : orbit z ⊆ (p.aroots K).toFinset := by
    intro x hx
    obtain ⟨g,rfl⟩ := mem_orbit.mp hx
    refine Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨(monic d f).ne_zero,?_⟩)
    change aeval (g.restrictScalars ℤ z) (relationPoly d f) = _
    rw [aeval_algHom_apply,h,map_zero]
  refine (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans ?_)
  exact (card_roots' _).trans (natDegree_map_le.trans (degree d f).le)

theorem expression_bound {ι : Type} [Fintype ι] (v : ι → K)
    (h : ∀ i, aeval (v i) (relationPoly d f) = 0)
    (he : ∀ g t : G, (∀ i, g (v i) = t (v i)) → g z = t z) :
    (orbit z).card ≤ (d+1)^Fintype.card ι := by
  choose g hg using fun x : ↥(orbit z) => mem_orbit.mp x.property
  let p : ↥(orbit z) → ((i : ι) → ↥(orbit (v i))) :=
    fun x i => ⟨g x (v i),mem_orbit.mpr ⟨g x,rfl⟩⟩
  have hp : Function.Injective p := by
    intro x y hxy
    apply Subtype.ext
    rw [← hg,← hg]
    exact he (g x) (g y) (fun i => congrArg Subtype.val (congrFun hxy i))
  have ht := Fintype.card_le_of_injective p hp
  rw [Fintype.card_coe,Fintype.card_pi] at ht
  refine ht.trans ?_
  calc
    _ ≤ ∏ _ : ι, (d+1) := Finset.prod_le_prod fun i _ => by
      rw [Fintype.card_coe]
      exact orbit_bound (h i)
    _ = _ := by rw [Finset.prod_const,Finset.card_univ]

#print axioms orbit_bound
#print axioms expression_bound
end CubicMin.Machine.Relation
