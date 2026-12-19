import CubicExplicitScalar

/-! Work in the splitting field in the fixed algebraic closure. Count embeddings by their images on the roots. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Polynomial
open Fintype (card)


def cover (p : ℤ[X]) : IntermediateField ℚ Galois.K :=
  IntermediateField.adjoin ℚ (p.rootSet Galois.K)

variable (p : ℤ[X])

instance split_cover : (p.map (algebraMap ℤ ℚ)).IsSplittingField ℚ (cover p) := by
  have : IsAlgClosed Galois.K := IsAlgClosure.isAlgClosed ℚ
  have h := IntermediateField.adjoin_rootSet_isSplittingField
    (K := ℚ) (L := Galois.K) (p := p.map (algebraMap ℤ ℚ)) (IsAlgClosed.splits _)
  rw [rootSet_map] at h
  exact h

instance nf_cover : NumberField (cover p) := by
  let := Polynomial.IsSplittingField.finiteDimensional (cover p) (p.map (algebraMap ℤ ℚ))
  exact NumberField.of_module_finite ℚ (cover p)

instance normal_cover : Normal ℚ (cover p) := Normal.of_isSplittingField (p.map (algebraMap ℤ ℚ))

def generator (i : p.rootSet Galois.K) : cover p :=
  ⟨i.val,IntermediateField.subset_adjoin ℚ _ i.property⟩

theorem generator_root (i : p.rootSet Galois.K) : aeval (generator p i) p = 0 := by
  apply (cover p).val.injective
  change (cover p).val.restrictScalars ℤ (aeval (generator p i) p) = _
  rw [← aeval_algHom_apply,map_zero]
  exact (mem_rootSet.mp i.property).2

theorem generator_ext (σ τ : Emb (cover p))
    (h : ∀ i, σ (generator p i) = τ (generator p i)) : σ = τ :=
  IntermediateField.adjoin_algHom_ext ℚ (s := p.rootSet Galois.K) (fun x hx => h ⟨x,hx⟩)

theorem root_count (L : Type) [Field L] [CharZero L] :
    card (p.rootSet L) ≤ p.natDegree := by
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  exact p.ncard_rootSet_le L

theorem degree_bound : finrank ℚ (cover p) ≤ (p.natDegree+1)^p.natDegree := by
  have hh (σ : Emb (cover p)) (i : p.rootSet Galois.K) :
      σ (generator p i) ∈ p.rootSet ℂ := by
    refine mem_rootSet.mpr ⟨(mem_rootSet.mp i.property).1,?_⟩
    change aeval (σ.restrictScalars ℤ (generator p i)) p = _
    rw [aeval_algHom_apply,generator_root,map_zero]
  let a : Emb (cover p) → p.rootSet Galois.K → p.rootSet ℂ := fun σ i => ⟨_,hh σ i⟩
  have he : Function.Injective a := fun σ τ e => generator_ext p σ τ fun i =>
    congrArg Subtype.val (congrFun e i)
  have ht := Fintype.card_le_of_injective a he
  rw [Fintype.card_fun,AlgHom.card] at ht
  apply ht.trans
  exact (Nat.pow_le_pow_left ((root_count p ℂ).trans (Nat.le_succ _)) _).trans
    (Nat.pow_le_pow_right (by omega) (root_count p Galois.K))

#print axioms degree_bound
end CubicMin.Explicit
