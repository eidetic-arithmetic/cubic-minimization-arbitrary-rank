import TernaryNormOptimizer
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-! Construction of the centered norm chart from ordinary number-field
data and the polynomial identity on the integer lattice. -/
namespace CubicEmbeddingPresentation
open NumberField CubicPolyhedra TernaryLeading TernaryRationalZero TernaryNormTranslation
open CubicFieldNormChart CubicFieldQuadraticJet TernaryAffineDescent TernaryUnitDescent
open IntegralUnitPeriod OneRecessionDirection
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K]

abbrev realComplex (σ : K →+* ℝ) := Complex.ofRealHom.comp σ

theorem fixed_real (σ : K →+* ℝ) : ComplexEmbedding.conjugate (realComplex σ)=realComplex σ := by
  ext x; exact Complex.conj_ofReal _

theorem distinct_places (σ : K →+* ℝ) (τ : K →+* ℂ) (hn : ¬ComplexEmbedding.IsReal τ) :
    InfinitePlace.mk τ≠InfinitePlace.mk (realComplex σ) := by
  intro h
  rcases InfinitePlace.mk_eq_iff.mp h with he|he
  · exact hn (he ▸ fixed_real σ)
  · have hh := congrArg ComplexEmbedding.conjugate he
    change star (star τ)=star (realComplex σ) at hh
    rw [star_star] at hh
    have hτ : τ=realComplex σ := hh.trans (fixed_real σ)
    exact hn (hτ ▸ fixed_real σ)

def rows (σ : K →+* ℝ) (τ : K →+* ℂ) : Fin 3 → (K →+* ℂ) :=
  ![realComplex σ,τ,ComplexEmbedding.conjugate τ]

noncomputable def embeddings (σ : K →+* ℝ) (τ : K →+* ℂ) (hdeg : Module.finrank ℚ K=3)
    (hn : ¬ComplexEmbedding.IsReal τ) : Fin 3 ≃ (K →ₐ[ℚ] ℂ) := by
  classical
  have h₁ : realComplex σ≠τ := fun h => hn (h ▸ fixed_real σ)
  have h₂ : realComplex σ≠ComplexEmbedding.conjugate τ := by
    intro h
    exact distinct_places σ τ hn (InfinitePlace.mk_eq_iff.mpr (Or.inr h.symm))
  have h₃ : τ≠ComplexEmbedding.conjugate τ := fun h => hn h.symm
  have hi : Function.Injective (rows σ τ) := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [rows,eq_comm]
  have hb : Function.Bijective (rows σ τ) := (Fintype.bijective_iff_injective_and_card _).2
    ⟨hi,by rw [Fintype.card_fin,Embeddings.card,hdeg]⟩
  exact (Equiv.ofBijective _ hb).trans RingHom.equivRatAlgHom

theorem field_norm (σ : K →+* ℝ) (τ : K →+* ℂ) (hdeg : Module.finrank ℚ K=3)
    (hn : ¬ComplexEmbedding.IsReal τ) (z : K) :
    (Algebra.norm ℚ z:ℝ)=σ z*Complex.normSq (τ z) := by
  apply Complex.ofReal_injective
  let e := embeddings σ τ hdeg hn
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ z
  rw [← e.prod_comp (fun φ : K →ₐ[ℚ] ℂ => φ z),Fin.prod_univ_three] at h
  change (Algebra.norm ℚ z:ℂ)=(σ z:ℂ)*τ z*(starRingEnd ℂ) (τ z) at h
  rw [mul_assoc,Complex.mul_conj] at h
  simpa using h

theorem separation (σ : K →+* ℝ) (τ : K →+* ℂ) (hdeg : Module.finrank ℚ K=3)
    (hn : ¬ComplexEmbedding.IsReal τ) (b : Basis (Fin 3) ℤ (𝓞 K)) :
    Function.Injective (fun x : Fin 3 → ℝ => (obs b σ x,obs b τ x)) := by
  classical
  let e := embeddings σ τ hdeg hn
  let q := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) K b
  let D := Algebra.embeddingsMatrixReindex ℚ ℂ q e
  have hD : D.det≠0 := by
    intro hz
    have hh := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ q e
    change algebraMap ℚ ℂ (Algebra.discr ℚ q)=D.det^2 at hh
    rw [hz,zero_pow (by decide : 2≠0)] at hh
    exact ((map_ne_zero (algebraMap ℚ ℂ)).2 (Algebra.discr_not_zero_of_basis ℚ q)) hh
  intro x y he
  have hS := congrArg Prod.fst he
  have hT := congrArg Prod.snd he
  change obs b σ x=obs b σ y at hS
  change obs b τ x=obs b τ y at hT
  have hC := congrArg (starRingEnd ℂ) hT
  have h0 := congrArg (fun a : ℝ => (a:ℂ)) hS
  have act (j : Fin 3) (i : Fin 3) : D i j=rows σ τ j ((b i:𝓞 K):K) := by
    change rows σ τ j (q i)=_
    rw [show q i=((b i:𝓞 K):K) from Basis.localizationLocalization_apply ..]
  have hi : (fun i => (x i:ℂ))=(fun i => (y i:ℂ)) := by
    apply Matrix.vecMul_injective_of_isUnit (D.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hD))
    funext j
    change (∑ i,(x i:ℂ)*D i j)=∑ i,(y i:ℂ)*D i j
    simp only [act]
    fin_cases j
    · simpa [rows,obs,realComplex] using h0
    · simpa [rows,obs] using hT
    · simpa [rows,obs] using hC
  exact funext fun i => Complex.ofReal_injective (congrFun hi i)

structure Presentation (K : Type*) [Field K] [NumberField K] (f : Objective 3) where
  degree : Module.finrank ℚ K=3
  basis : Basis (Fin 3) ℤ (𝓞 K)
  realPlace : K →+* ℝ
  complexPlace : K →+* ℂ
  nonreal : ¬ComplexEmbedding.IsReal complexPlace
  lattice : Mat 3
  fullRank : lattice.det≠0
  scale : ℚ
  scale_pos : 0<scale
  norm_identity : ∀ x : Point 3,evaluate (homogeneous f) x=scale*Algebra.norm ℚ
    ((basis.equivFun.symm (lattice.mulVec x):𝓞 K):K)
  positive : ∀ j,0<weight basis realPlace lattice j
  interior : ∀ x : Fin 3 → ℝ,(∀ i,0≤x i) → x≠0 → obs basis complexPlace (realImage lattice x)=0 → ∀ i,0<x i

noncomputable def factors (f : Objective 3) (P : Presentation K f) (x : Fin 3 → ℝ) :=
  (P.scale:ℝ)*obs P.basis P.realPlace (realImage P.lattice x)*
    Complex.normSq (obs P.basis P.complexPlace (realImage P.lattice x))

theorem factors_integral (f : Objective 3) (P : Presentation K f) (x : Point 3) :
    form f (castPoint x)=factors f P (castPoint x) := by
  have he := (homogeneous_spec f).2 x
  rw [P.norm_identity,Rat.cast_mul,field_norm P.realPlace P.complexPlace P.degree P.nonreal] at he
  have ha : realImage P.lattice (castPoint x)=(fun i => (P.lattice.mulVec x i:ℝ)) := by
    funext i; simp [realImage,Matrix.mulVec,dotProduct,castPoint]
  rw [factors,ha,obs_integral,obs_integral]; linarith only [he]

theorem factors_real (f : Objective 3) (P : Presentation K f) (x : Fin 3 → ℝ) :
    form f x=factors f P x := by
  have hd : DenseRange (fun q : Weights => ratVec q) := DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have hf : Continuous (factors f P) := by
    let M := CubicFieldExpansion.observations P.basis P.realPlace P.complexPlace P.lattice
    have hc := M.continuous_of_finiteDimensional
    exact (continuous_const.mul (continuous_fst.comp hc)).mul (Complex.continuous_normSq.comp (continuous_snd.comp hc))
  apply congrFun (hd.equalizer (form_cont f) hf ?_) x
  funext q
  let D := denominator q
  let W := integral q
  have hD : (0:ℝ)<D := by exact_mod_cast denom_pos q
  have he : castPoint W=(D:ℝ) • ratVec q := by
    funext i; change (W i:ℝ)=(D:ℝ)*(q i:ℝ); rw [mul_comm]; exact_mod_cast integral_eq q i
  have h := factors_integral f P W
  rw [he,show form f ((D:ℝ) • ratVec q)=(D:ℝ)^3*form f (ratVec q) from form_scale ..] at h
  have hscale : factors f P ((D:ℝ) • ratVec q)=(D:ℝ)^3*factors f P (ratVec q) := by
    simp [factors,real_smul,obs_smul,Complex.normSq_mul,Complex.normSq_ofReal]; ring
  rw [hscale] at h; exact mul_left_cancel₀ (pow_ne_zero 3 hD.ne') h

noncomputable def origin (f : Objective 3) (P : Presentation K f) : Origin K f where
  degree := P.degree
  basis := P.basis
  realPlace := P.realPlace
  complexPlace := P.complexPlace
  lattice := P.lattice
  fullRank := P.fullRank
  origin := 0
  scale := P.scale
  scale_pos := P.scale_pos
  constant := 0
  value x := by simpa using P.norm_identity x
  leading x := ((homogeneous_spec f).1 x).trans (factors_real f P x)
  separates := by
    intro x y h
    have he := separation P.realPlace P.complexPlace P.degree P.nonreal P.basis h
    let A := (Int.castRingHom ℝ).mapMatrix P.lattice
    have hdet : A.det≠0 := by rw [show A.det=(P.lattice.det:ℝ) from (Int.castRingHom ℝ).map_det _ |>.symm]; exact_mod_cast P.fullRank
    exact Matrix.mulVec_injective_of_isUnit (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)) he
  positive := P.positive
  interior := P.interior
  centered := rfl
  pure := rfl
  distinct := distinct_places P.realPlace P.complexPlace P.nonreal

def solve (f : Objective 3) (h : Nonempty (Presentation K f)) :=
  TernaryNormOptimizer.solve f (h.map (origin f))

theorem solve_correct (f : Objective 3) (h : Nonempty (Presentation K f)) :
    IntegerLineOptimizer.Correct (evaluate f) TernarySlices.nonneg (solve f h) :=
  TernaryNormOptimizer.solve_correct f (h.map (origin f))

end CubicEmbeddingPresentation
