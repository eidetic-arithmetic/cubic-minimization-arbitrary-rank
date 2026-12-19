import CubicExplicitScreen

/-! An increasing box of rational tests enforces genericity. Conversely, any fixed box of tests eventually holds on a sequence with generic limit. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Powers Filter Pivot
open Fintype (card)
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {D : Dialect} {x : Space ι} {u : ℕ → Space ι}


theorem entries_eq (l : Form ι) (x : Space ι) :
    Pivot.entries l ⬝ᵥ x = l x := by
  rw [Form.expand]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem generic_limit (hu : TrackV u x) (h : ∀ᶠ N in along, FreeOf N (u N)) : Generic x := by
  intro l hl h₀ v
  obtain ⟨t,ht,-,he⟩ := hl.clear
  have hz : ZedV (Pivot.entries (t • l)) := he
  have hs := ((he.rat.std.onTrack hu).zero.mp (by rw [LinearMap.smul_apply,h₀,smul_zero]))
  obtain ⟨N,hN,hb,hy⟩ := (h.and (hz.std.box.and hs)).exists
  have hh := hN _ hz hb ((entries_eq _ _).trans hy)
  have hv := (entries_eq (t • l) v).symm
  rw [hh,zero_dotProduct,LinearMap.smul_apply,smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left ht.ne'

theorem generic_free (hg : Generic x) (hu : TrackV u x) (c : ℕ) :
    ∀ᶠ N in along, FreeOf c (u N) := by
  have h : ∀ᶠ N in along, ∀ d : ι → RCF.Small c, dot (RCF.point d) (u N) = 0 →
      RCF.point d = 0 := by
    refine eventually_all.mpr fun d => ?_
    by_cases e : RCF.point d = 0
    · exact Eventually.of_forall fun _ _ => e
    have hr := (dot_integral (RCF.point_zed d)).rat
    have hn : ∀ᶠ N in along, dot (RCF.point d) (u N) ≠ 0 := by
      apply Ultrafilter.eventually_not.mpr
      intro hh
      have hz := hg hr ((hr.std.onTrack hu).zero.mpr hh)
      exact e (funext fun j => (dot_unit _ _).symm.trans (hz _))
    exact hn.mono fun _ h' he => (h' he).elim
  filter_upwards [h] with N hN
  intro a ha hb he
  obtain ⟨d,rfl⟩ := RCF.point_of ha hb
  exact hN d ((dot_eq ..).trans he)

theorem generic_coord (hg : Generic x) (i : ι) : x i ≠ 0 := by
  intro h
  have hv := hg (l := coord i) (fun j => (unitV_zed j i).rat) h (unitV i)
  simp [unitV_eq] at hv

theorem generic_nonzero [Nonempty ι] (hg : Generic x) (hu : TrackV u x) :
    ∀ᶠ N in along, u N ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply Ultrafilter.eventually_not.mpr
  intro he
  exact generic_coord hg i ((hu i).zero.mpr (he.mono fun _ e => congrFun e i))

#print axioms generic_limit
#print axioms generic_free
end CubicMin.Explicit
