import CubicTernaryTraceMatrix
import CubicStrictCellFaces
namespace CubicPowerAxis
open CubicPolyhedra NumberField CubicNormPolyhedron CubicCertificateLattice CubicNormCertificates
open CubicTernaryPowerSignature CubicTernaryTraceMatrix CubicStrictCellFaces CubicPrincipalStates
open scoped NumberField Matrix
variable {K : Type*} [Field K] [NumberField K]

theorem real_axis (σ : K →+* ℝ) (τ : K →+* ℂ) (deg : Module.finrank ℚ K=3)
    (non : ¬ComplexEmbedding.IsReal τ) (u : Fin 3 → 𝓞 K) (t : 𝓞 K) :
    let z := τ (t:K)
    let θ := σ (t:K)
    ((matrix u t).map (Int.castRingHom ℝ)).mulVec (axis z.re |z.im|)=
      ((θ-z.re)^2+z.im^2) • (fun i => σ (u i:K)) := by
  intro z θ
  have e (i j : Fin 3) : (matrix u t i j:ℝ)=θ^j.val*σ (u i:K)+2*(z^j.val*τ (u i:K)).re := by
    rw [←Rat.cast_intCast,entry,trace_real σ τ deg non,map_mul,map_mul,map_pow,map_pow]
  funext i
  simp [Matrix.mulVec,dotProduct,axis,Fin.sum_univ_three,e,sq_abs,pow_two,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem backward_axis (M : Mat) (det : M.det≠0) (D : ℤ) (dn : D≠0) (u v : ℝ) :
      axisParameter (D • M.adjugate) u v=((D:ℝ)*(M.det:ℝ))⁻¹ • ((M.map (Int.castRingHom ℝ)).mulVec (axis u v)) := by
  have el (i j : Fin 3) : backward (D • M.adjugate) i j=((D:ℚ)*(M.det:ℚ))⁻¹*(M i j:ℚ) := by
    unfold backward
    rw [Matrix.det_smul,Matrix.det_adjugate,Matrix.adjugate_smul,Matrix.adjugate_adjugate']
    simp only [Fintype.card_fin,Matrix.smul_apply,Matrix.map_apply,Int.coe_castRingHom,smul_eq_mul,
      Int.cast_mul,Int.cast_pow]
    norm_num
    field_simp [show (D:ℚ)≠0 by exact_mod_cast dn,show (M.det:ℚ)≠0 by exact_mod_cast det] <;> ring
  funext i
  change (∑ j,((backward (D • M.adjugate) i j:ℚ):ℝ)*axis u v j)=
    ((D:ℝ)*(M.det:ℝ))⁻¹*∑ j,(M i j:ℝ)*axis u v j
  simp only [el,Rat.cast_mul,Rat.cast_inv,Rat.cast_intCast,Finset.mul_sum,mul_assoc]
end CubicPowerAxis
