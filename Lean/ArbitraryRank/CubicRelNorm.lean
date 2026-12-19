import CubicCongruence

/-! A quantitative separation lemma for algebraic integers. The product over the distinct conjugates is a rational algebraic integer. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois



def orbit (z : K) := (orbit_finite z).toFinset
@[simp] theorem mem_orbit {x z : K} : x ∈ orbit z ↔ ∃ g : G, g z = x :=
  (orbit_finite z).mem_toFinset
theorem self (z : K) : z ∈ orbit z := mem_orbit.mpr ⟨1,rfl⟩
theorem stable (g : G) {z x : K} (hx : x ∈ orbit z) : g x ∈ orbit z := by
  obtain ⟨h,rfl⟩ := mem_orbit.mp hx
  exact mem_orbit.mpr ⟨g*h,rfl⟩

theorem product_fixed (z : K) (g : G) : g (∏ x ∈ orbit z, x) = ∏ x ∈ orbit z, x := by
  rw [map_prod]
  exact Finset.prod_bij' (fun x _ => g x) (fun x _ => g.symm x)
    (fun _ => stable g) (fun _ => stable g.symm)
    (fun _ _ => g.symm_apply_apply _) (fun _ _ => g.apply_symm_apply _) (fun _ _ => rfl)

theorem norm_lower {z : K} (hi : IsIntegral ℤ z) (hz : z ≠ 0) :
    1 ≤ ∏ x ∈ orbit z, ‖embed x‖ := by
  have ht : IsIntegral ℤ (∏ x ∈ orbit z, x) := by
    apply IsIntegral.prod
    intro x hx
    obtain ⟨g,rfl⟩ := mem_orbit.mp hx
    exact hi.map (g.restrictScalars ℤ)
  obtain ⟨m,hm⟩ := ht.mem_range_ratCast_iff.mp ((fixed_iff _).mp (product_fixed z))
  have hn : m ≠ 0 := by
    intro h
    have he : (∏ x ∈ orbit z, x) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
      obtain ⟨g,rfl⟩ := mem_orbit.mp hx
      exact (map_ne_zero g).mpr hz
    apply he
    rw [← hm,h,Int.cast_zero]
  rw [← norm_prod,← map_prod,← hm,map_intCast,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hn

theorem separate {z : K} {R : ℝ} {n : ℕ} (hi : IsIntegral ℤ z) (hz : z ≠ 0)
    (hR : 1 ≤ R) (ho : (orbit z).card ≤ n) (hb : ∀ g : G, ‖embed (g z)‖ ≤ R) :
    1 ≤ ‖embed z‖ * R^n := by
  have he : (∏ x ∈ (orbit z).erase z, ‖embed x‖) ≤ R ^ n := by
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (g := fun _ => R) ?_).trans ?_
    · intro x hx
      obtain ⟨g,rfl⟩ := mem_orbit.mp (Finset.mem_of_mem_erase hx)
      exact hb _
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hR ((Finset.card_le_card (Finset.erase_subset ..)).trans ho)
  have hn := norm_lower hi hz
  rw [← Finset.mul_prod_erase _ _ (self z)] at hn
  exact hn.trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))

#print axioms norm_lower
#print axioms separate
end CubicMin.Machine.Relation
