import CubicExplicitAbsolute
import CubicExplicitEnvelope

/-! A normal field puts a copy of the chosen archimedean system at every infinite place. The common monic equation controls every conjugate. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Fintype (card)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]


theorem place_count (K : Type) [Field K] [NumberField K] :
    card (InfinitePlace K) ≤ finrank ℚ K := by
  rw [← InfinitePlace.sum_mult_eq]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun v : InfinitePlace K => fun _ =>
    (show 1 ≤ v.mult from InfinitePlace.mult_pos)

theorem conjugate [Normal ℚ K] (w v : InfinitePlace K) :
    ∃ σ : K ≃ₐ[ℚ] K, ∀ a, v (σ a) = w a := by
  have : IsGalois ℚ K := IsGalois.mk
  let f : (K ≃ₐ[ℚ] K) → Emb K := fun σ => v.embedding.toRatAlgHom.comp σ.toAlgHom
  have hi : Function.Injective f := by
    intro σ τ h
    ext a
    exact v.embedding.injective (DFunLike.congr_fun h a)
  have he : card (K ≃ₐ[ℚ] K) = card (Emb K) := by
    rw [AlgHom.card,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  obtain ⟨σ,hσ⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,he⟩).2 w.embedding.toRatAlgHom
  refine ⟨σ,fun a => ?_⟩
  rw [← v.norm_embedding_eq,← w.norm_embedding_eq]
  exact congrArg norm (show v.embedding (σ a) = w.embedding a from DFunLike.congr_fun hσ a)

theorem twist_dot (σ : K ≃ₐ[ℚ] K) (l : ι → K) (z : ι → ℤ) :
    (σ ∘ l) ⬝ᵥ intVec K z = σ (l ⬝ᵥ intVec K z) := by
  simp only [dotProduct,intVec,Function.comp_apply,map_sum,map_mul,map_intCast]

open Polynomial Machine.Relation
variable {B D d : ℕ} {f : ℕ → ℤ}

theorem Certified.all_heights (h : Certified B D d f) {x : ℝ*} (he : Equation D d f x)
    {z : ambient d f} (hz : Galois.Rel x z.val) (σ : ambient d f ≃ₐ[ℚ] ambient d f) :
    logHeight₁ (σ z) ≤ cap B := by
  let L := ambient d f
  have hr := (relate_equation hz).mp he
  have hq : aeval (D*z) (relationPoly d f) = 0 := by
    apply L.val.injective
    change L.val.restrictScalars ℤ (aeval (D*z) (relationPoly d f)) = _
    rw [← aeval_algHom_apply,map_mul,map_natCast,map_zero]
    exact hr
  apply h.height
  let φ := σ.toAlgHom.restrictScalars ℤ
  have heq : (D:ambient d f)*σ z = φ (D*z) := by rw [map_mul,map_natCast]; rfl
  rw [heq,aeval_algHom_apply,hq,map_zero]

#print axioms conjugate
#print axioms Certified.all_heights
end CubicMin.Explicit
