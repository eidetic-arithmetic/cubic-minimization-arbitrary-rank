import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import CubicAlgebraic

/-! A differential criterion for algebraicity. Lift an infinitesimal
displacement of a transcendence basis through a formally smooth
extension. This argument applies to the entire hyperreal field. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin

structure Delta where
  val : ℝ* →+ ℝ*
  product : ∀ x y, val (x*y) = x * val y + val x * y

namespace Delta
open Algebra TrivSqZeroExt

abbrev D := TrivSqZeroExt ℝ* ℝ*

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem smooth {ι : Type} {v : ι → ℝ*} (h : IsTranscendenceBasis ℚ v) :
    Algebra.FormallySmooth (Algebra.adjoin ℚ (Set.range v)) ℝ* := by
  let K := IntermediateField.adjoin ℚ (Set.range v)
  have : Algebra.IsAlgebraic K ℝ* := h.isAlgebraic_field
  have : Algebra.FormallyEtale K ℝ* := .of_isSeparable _ _
  have : Algebra.FormallySmooth (Algebra.adjoin ℚ (Set.range v)) K :=
    .of_isLocalization (nonZeroDivisors _)
  exact .comp _ K _

theorem extend {A : Type} [CommRing A] [Algebra A ℝ*] [Algebra.FormallySmooth A ℝ*]
    (l : A →+* D) (h : ∀ x, (l x).fst = algebraMap A ℝ* x) :
    ∃ f : ℝ* →+* D, (∀ x, (f x).fst = x) ∧ ∀ x, f (algebraMap A ℝ* x) = l x := by
  let : Algebra A D := l.toAlgebra
  let g : D →ₐ[A] ℝ* := { (fstHom ℝ* ℝ* ℝ*).toRingHom with commutes' := h }
  have hg : Function.Surjective g := TrivSqZeroExt.fst_surjective
  have hn : IsNilpotent (RingHom.ker g) :=
    ⟨2,show kerIdeal ℝ* ℝ* ^ 2 = ⊥ from kerIdeal_sq _ _⟩
  let f := FormallySmooth.liftOfSurjective (AlgHom.id A ℝ*) g hg hn
  exact ⟨f.toRingHom,FormallySmooth.liftOfSurjective_apply _ _ hg hn,f.commutes⟩

theorem lift_basis {ι : Type} {v : ι → ℝ*} (h : IsTranscendenceBasis ℚ v) :
    ∃ f : ℝ* →+* D, (∀ x, (f x).fst = x) ∧ ∀ i, (f (v i)).snd = 1 := by
  let B := Algebra.adjoin ℚ (Set.range v)
  let w : ι → D := fun i => (v i,1)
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

theorem exists_delta {x : ℝ*} (h : Transcendental ℚ x) :
    ∃ δ : Delta, δ.val x = 1 := by
  have hi : AlgebraicIndepOn ℚ id {x} :=
    (algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set ℝ*))).mpr h
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_superset hi
  obtain ⟨f,hf,he⟩ := lift_basis hb
  let d : ℝ* →+ ℝ* := {
    toFun := fun y => (f y).snd
    map_zero' := by rw [map_zero,snd_zero]
    map_add' := fun y z => by rw [map_add,snd_add] }
  refine ⟨⟨d,?_⟩,he ⟨x,hs rfl⟩⟩
  intro y z
  change (f (y*z)).snd = y * (f z).snd + (f y).snd * z
  rw [map_mul,snd_mul,hf,hf,op_smul_eq_mul,smul_eq_mul]

theorem algebraic {x : ℝ*} (h : ∀ δ : Delta, δ.val x = 0) : IsAlgebraic ℚ x := by
  by_contra hn
  obtain ⟨δ,he⟩ := exists_delta hn
  exact zero_ne_one ((h δ).symm.trans he)

end Delta
#print axioms Delta.algebraic
end CubicMin
