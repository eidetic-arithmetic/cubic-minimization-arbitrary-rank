import CubicFieldFactor

/-! Primitive summands of a faithful marked tensor. No field-degree or
height estimates enter the refinement. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
open Module
variable {ι : Type} {F : Tensor ι} {P Q R : M ι}

def Under (P Q : M ι) : Prop := ∀ x, Q (P x) = P x

namespace Under
theorem trans (h : Under P Q) (hr : Under Q R) : Under P R := by
  intro x
  simpa only [h x] using hr (P x)

theorem conjugate (h : Under P Q) (g : G) : Under (twist g P) (twist g Q) := by
  intro x; simp only [twist_apply,act_inv];rw [h _]

theorem le (h : Under P Q) : LinearMap.range P ≤ LinearMap.range Q := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,h x⟩

theorem of_le (h : LinearMap.range P ≤ LinearMap.range Q) (hq : F.Factor Q) : Under P Q := by
  intro x
  obtain ⟨y,hy⟩ := h (LinearMap.mem_range_self P x)
  rw [← hy,hq.idem]

theorem antisymm (h : Under P Q) (h' : Under Q P) (hf : F.Faithful)
    (hp : F.Factor P) (hq : F.Factor Q) : P = Q := by
  apply LinearMap.ext; intro x
  exact (h x).symm.trans ((hq.commute hp.toCenter hf _).trans (h' x))
end Under

namespace Tensor

structure Atom (F : Tensor ι) (P : M ι) : Prop extends Factor F P where
  nonzero : P ≠ 0
  minimal : ∀ ⦃Q⦄, F.Factor Q → Under Q P → Q ≠ 0 → Q = P

theorem Factor.refine [Fintype ι] (h : F.Factor P) (hf : F.Faithful) (hn : P ≠ 0) :
    ∃ Q, F.Atom Q ∧ Under Q P := by
  classical
  let pred := fun n : ℕ => ∃ Q, F.Factor Q ∧ Under Q P ∧ Q ≠ 0 ∧
    finrank K (LinearMap.range Q) = n
  have he : ∃ n, pred n := ⟨_,P,h,h.idem,hn,rfl⟩
  obtain ⟨Q,hq,hqp,hne,hd⟩ := Nat.find_spec he
  refine ⟨Q,⟨hq,hne,?_⟩,hqp⟩
  intro R hr hrq hr'
  have hl := Nat.find_min' he (m := finrank K (LinearMap.range R))
    ⟨R,hr,hrq.trans hqp,hr',rfl⟩
  have heq := Submodule.eq_of_le_of_finrank_le hrq.le (hd.le.trans hl)
  exact hrq.antisymm (Under.of_le heq.ge hr) hf hr hq

namespace Atom

theorem conjugate (h : F.Atom P) (g : G) : F.Atom (twist g P) := by
  refine ⟨h.toFactor.conjugate g,fun he => h.nonzero (twist_inj g (he.trans (twist_zero g).symm)),?_⟩
  intro Q hq hq' hn
  have ht := hq'.conjugate g⁻¹
  rw [twist_inv] at ht
  have hl := h.minimal (hq.conjugate g⁻¹) ht
    (fun he => hn (twist_inj g⁻¹ (he.trans (twist_zero _).symm)))
  rw [← hl,twist_inv']

theorem orthogonal (hp : F.Atom P) (hq : F.Atom Q) (hf : F.Faithful)
    (hn : P ≠ Q) (x) : P (Q x) = 0 := by
  have h := hp.comp hq.toFactor hf
  have he : P.comp Q = 0 := by
    by_contra h0
    have h1 := hp.minimal h (fun _ => hp.idem _) h0
    have h2 := hq.minimal h (fun y => by
      simp only [LinearMap.comp_apply,hq.commute hp.toCenter hf,hq.idem]) h0
    exact hn (h1.symm.trans h2)
  exact DFunLike.congr_fun he x

theorem dichotomy (h : F.Atom P) (hq : F.Factor Q) (hf : F.Faithful) :
    Under P Q ∨ ∀ x, Q (P x) = 0 := by
  by_cases h0 : Q.comp P = 0
  · exact Or.inr fun x => DFunLike.congr_fun h0 x
  have he := h.minimal (hq.comp h.toFactor hf) (fun y => by
    simp only [LinearMap.comp_apply,h.commute hq.toCenter hf,h.idem]) h0
  exact Or.inl fun x => DFunLike.congr_fun he x

theorem finite [Fintype ι] (hf : F.Faithful) : Set.Finite {P | F.Atom P} := by
  let I := {P // F.Atom P}
  have hw (i : I) : ∃ x, i.val x ≠ 0 := by
    by_contra! h
    exact i.property.nonzero (LinearMap.ext h)
  choose x hx using hw
  let v := fun i : I => i.val (x i)
  have hi : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro s g h i hi
    have he := congrArg i.val h
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i hi] at he
    · rw [map_smul,show i.val (v i) = v i from i.property.idem _] at he
      exact (smul_eq_zero.mp he).resolve_right (hx i)
    intro j _ hj
    rw [map_smul,i.property.orthogonal j.property hf (fun e => hj (Subtype.ext e.symm)),smul_zero]
  exact hi.finite

end Atom
end Tensor

#print axioms Tensor.Factor.refine
#print axioms Tensor.Atom.finite
end CubicMin.Galois
