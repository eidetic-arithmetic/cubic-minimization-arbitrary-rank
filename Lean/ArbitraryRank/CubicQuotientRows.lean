import CubicSignDomain

/-! Integral characters for a quotient of rational spaces. Select
independent restrictions of the defining equations of U to V.
Surjectivity on the real spaces suffices. No surjectivity on integer
points or splitting of their lattice is used. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι : Type} [Fintype ι] {M : Op ι}

theorem RatSpace.integral {V : Submodule ℝ* (Space ι)} (h : RatSpace V) :
    ∃ (κ : Type) (_ : Fintype κ) (l : κ → Form ι), (∀ i, IntL (l i)) ∧
      ∀ x, x ∈ V ↔ ∀ i, l i x = 0 := by
  obtain ⟨s,hs,he⟩ := h.equations
  choose r hr _ hi using fun i : s => (hs i i.property).clear
  refine ⟨s,inferInstance,fun i => r i • i.val,hi,fun x => ?_⟩
  rw [he]
  simp only [LinearMap.smul_apply,smul_eq_mul,mul_eq_zero]
  refine ⟨fun hh i => Or.inr (hh i i.property),fun hh l hl => ?_⟩
  exact (hh ⟨l,hl⟩).resolve_left (hr _).ne'

namespace SignDomain

structure QuotientRows (d : SignDomain M) where
  K : Type
  [finite : Fintype K]
  p : MapV ι K
  integral : ZMap p
  ker : ∀ x ∈ d.V, p x = 0 ↔ x ∈ d.U
  onto : ∀ y, ∃ x ∈ d.V, p x = y

attribute [instance] QuotientRows.finite

theorem quotientRows (d : SignDomain M) : Nonempty d.QuotientRows := by
  obtain ⟨κ,_,l,hl,he⟩ := d.small.integral
  let f := fun i => (l i).domRestrict d.V
  obtain ⟨K,a,ha,hs,hi⟩ := exists_linearIndependent' ℝ* f
  let : Fintype K := Fintype.ofInjective a ha
  let p : MapV ι K := LinearMap.pi (l ∘ a)
  refine ⟨K,p,fun _ hx i => (hl (a i)).eval hx,?_,?_⟩
  · intro x hx
    rw [he]
    refine ⟨fun hz i => ?_,fun hh => funext fun j => hh _⟩
    have hm : f i ∈ Submodule.span ℝ* (Set.range (f ∘ a)) := by
      rw [hs]
      exact Submodule.subset_span (Set.mem_range_self _)
    obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ*).mp hm
    change f i ⟨x,hx⟩ = _
    rw [← hu,LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [LinearMap.smul_apply,show (f ∘ a) j ⟨x,hx⟩ = 0 from congrFun hz j,smul_zero]
  · suffices Function.Surjective (p.domRestrict d.V) by
      intro y
      obtain ⟨x,hx⟩ := this y
      exact ⟨_,x.property,hx⟩
    rw [← LinearMap.range_eq_top]
    by_contra hn
    obtain ⟨g,hg,hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
    have hz : ∑ j, g (unitV j) • (f ∘ a) j = 0 := by
      apply LinearMap.ext
      intro x
      have hh : g (p x) = 0 := hk (LinearMap.mem_range_self (p.domRestrict d.V) x)
      rw [Form.expand] at hh
      rw [LinearMap.sum_apply,LinearMap.zero_apply,← hh]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hzero := Fintype.linearIndependent_iff.mp hi _ hz
    exact hg (LinearMap.ext fun x => by rw [Form.expand];simp [hzero])

#print axioms quotientRows
end SignDomain
end CubicMin
