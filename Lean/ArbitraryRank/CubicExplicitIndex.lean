import CubicExplicitBound

/-! An integral family has discriminant an integral square times the field discriminant. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Fintype (card)
variable {K : Type} [Field K] [NumberField K]


theorem index_formula {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ ι) (x : ι → K) (h : ∀ i, IsIntegral ℤ (x i)) :
    ∃ a : ℤ, Algebra.discr ℚ x = (a:ℚ)^2 * (discr K : ℚ) := by
  let y : ι → 𝓞 K := fun i => ⟨x i,h i⟩
  let B := RingOfIntegers.basis K
  let M : Matrix ι ι ℤ := Matrix.of fun i j => B.repr (y i) (e.symm j)
  let P := M.map (algebraMap ℤ ℚ)
  let b := ⇑(integralBasis K) ∘ e.symm
  have he : (P.map (algebraMap ℚ K)).mulVec b = x := by
    funext i
    have hh := (e.symm.sum_comp fun j => B.repr (y i) j • B j).trans (B.sum_repr (y i))
    have ha := congrArg (algebraMap (𝓞 K) K) hh
    rw [map_sum] at ha
    change _ = (algebraMap (𝓞 K) K) (y i)
    refine Eq.trans ?_ ha
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.map_apply,P,M,Matrix.of_apply,b,Function.comp_apply,
      integralBasis_apply,B,map_mul,algebraMap_int_eq,Int.coe_castRingHom,map_intCast,zsmul_eq_mul]
  refine ⟨M.det,?_⟩
  have hp : P.det = (M.det:ℚ) := by
    change P.det = algebraMap ℤ ℚ M.det
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
  rw [← he,Algebra.discr_of_matrix_mulVec,hp,coe_discr]
  exact congrArg ((M.det:ℚ)^2 * ·) (Algebra.discr_reindex ℚ (integralBasis K) e)

theorem power_index {n : ℕ} (e : Fin n ≃ (K →ₐ[ℚ] ℂ)) {z : K} (hz : IsIntegral ℤ z) :
    ∃ a : ℤ, (Matrix.vandermonde (fun i => e i z)).det ^ 2 = (a:ℂ)^2 * (discr K : ℂ) := by
  let x : Fin n → K := fun i => z^i.val
  have hc : card (Free.ChooseBasisIndex ℤ (𝓞 K)) = n :=
    (finrank_eq_card_basis (integralBasis K)).symm.trans
      ((AlgHom.card ℚ K ℂ).symm.trans ((Fintype.card_congr e).symm.trans (Fintype.card_fin _)))
  obtain ⟨a,ha⟩ := index_formula (Fintype.equivFinOfCardEq hc) x (fun _ => hz.pow _)
  have hv : Algebra.embeddingsMatrixReindex ℚ ℂ x e =
      (Matrix.vandermonde fun i => e i z).transpose := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex,Algebra.embeddingsMatrix,x]
  refine ⟨a,?_⟩
  have ht := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ x e
  rw [hv,Matrix.det_transpose,ha,map_mul,map_pow,map_intCast,map_intCast] at ht
  exact ht.symm

#print axioms power_index
end CubicMin.Explicit
