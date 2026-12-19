import CubicFlatField

/-! Independent values can be assigned arbitrary formal derivatives.
The target field includes nonstandard reals. No continuity or
compatibility with analytic differentiation is asserted. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Delta
open Algebra TrivSqZeroExt
theorem prescribe {ι : Type} {v : ι → ℝ*} (h : IsTranscendenceBasis ℚ v) (d : ι → ℝ*) :
    ∃ f : ℝ* →+* D, (∀ x, (f x).fst = x) ∧ ∀ i, (f (v i)).snd = d i := by
  let B := Algebra.adjoin ℚ (Set.range v)
  let w : ι → D := fun i => (v i,d i)
  let e := h.1.aevalEquiv
  let p : MvPolynomial ι ℚ →ₐ[ℚ] D := MvPolynomial.aeval w
  let l := p.comp e.symm.toAlgHom
  have hl (a) : l (e a) = p a := by
    simp only [l,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply]
  have hp : (fstHom ℚ ℝ* ℝ*).comp p = MvPolynomial.aeval v := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, show p = MvPolynomial.aeval w from rfl,
      MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    rfl
  have hc : ∀ x, (l x).fst = algebraMap B ℝ* x := by
    intro x
    obtain ⟨a,rfl⟩ := e.surjective x
    rw [hl, h.1.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hp a
  have : Algebra.FormallySmooth B ℝ* := smooth h
  obtain ⟨f,hf,he⟩ := extend (A := B) l.toRingHom hc
  refine ⟨f,hf,fun i => ?_⟩
  have hi := he (e (MvPolynomial.X i))
  change f (algebraMap B ℝ* (e _)) = l (e _) at hi
  rw [h.1.algebraMap_aevalEquiv,MvPolynomial.aeval_X,hl,
    show p = MvPolynomial.aeval w from rfl,MvPolynomial.aeval_X] at hi
  rw [hi]
  rfl


theorem prescribed {ι : Type} {v : ι → ℝ*} (h : AlgebraicIndependent ℚ v)
    (d : ι → ℝ*) : ∃ δ : Delta, ∀ i, δ.val (v i) = d i := by
  classical
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_superset h.to_subtype_range
  let j : ι → s := fun i => ⟨v i,hs (Set.mem_range_self _)⟩
  have hj : Function.Injective j := fun _ _ he => h.injective (congrArg Subtype.val he)
  let w := Function.extend j d (fun _ => 0)
  obtain ⟨f,hf,he⟩ := prescribe hb w
  let a : ℝ* →+ ℝ* := {
    toFun := fun y => (f y).snd
    map_zero' := by rw [map_zero,snd_zero]
    map_add' := fun y z => by rw [map_add,snd_add] }
  refine ⟨⟨a,?_⟩,fun i => (he (j i)).trans (hj.extend_apply _ _ i)⟩
  intro y z
  change (f (y*z)).snd = y * (f z).snd + (f y).snd * z
  rw [map_mul,snd_mul,hf,hf,op_smul_eq_mul,smul_eq_mul]

#print axioms prescribed
end CubicMin.Delta
