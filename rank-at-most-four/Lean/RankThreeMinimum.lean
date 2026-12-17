import ThreeRecessionDirections
import TernaryConjugateAxes
import TernaryPlaneClassification
import TernaryLeadingDecision

/-! # Exact cubic minimization through recession rank three

The rational radical gives an affine fiber problem. In the complementary full-span
case the next three sections recover the integral lattice, complex place and orthant
geometry of a cubic norm. The exhaustion theorem combines these witnesses, and
`RankThreeMinimum.solve_correct` transports the answer to the input polyhedron. -/

/-! Optimize from the sparse coefficients whenever the homogeneous cubic has a
nontrivial rational radical. The direction is recovered by a decidable search. -/
namespace TernaryRadicalOptimizer
open CubicPolyhedra IntegerLineOptimizer TernarySlices CubicDifferences RationalProjection
open TernaryLeading TernarySecondOrder TernaryRationalZero CubicFieldQuadraticJet
open TernaryAffineDescent TernaryNormTranslation TernaryLineDescent TernaryMixedFibers
open OneRecessionDirection

abbrev Trial := Point 3 × Weights × ℚ
def pass (f : Objective 3) (t : Trial) :=
  (∃ i,0<t.1 i) ∧ TernaryCubicOptimizer.same (delta f t.1) (linearPoly t.2.1 t.2.2)=true
instance (f : Objective 3) (t : Trial) : Decidable (pass f t) :=
  inferInstanceAs (Decidable ((∃ i,0<t.1 i) ∧ _=true))

def run (f : Objective 3) (t : Trial) : Answer (Point 3) :=
  if ∃ i,t.1 i<0 then affineSolve f t.1 t.2.1 t.2.2 else affineFibers f t.1 t.2.1 t.2.2

theorem run_correct (f : Objective 3) (t : Trial) (h : pass f t) :
    Correct (evaluate f) nonneg (run f t) := by
  have he (x : Point 3) := (TernaryCubicOptimizer.same_eval h.2 x).trans (linear_eval ..)
  unfold run
  split
  · exact affine_correct f ⟨h.1,‹_›⟩ _ _ he
  · rename_i hn; push_neg at hn
    have ne : t.1≠0 := by rintro hh; obtain ⟨i,hi⟩ := h.1; simp [hh] at hi
    exact affineFibers_correct f ne hn _ _ he

theorem delta_quadratic (f : Objective 3) (v : Point 3) (x : Fin 3 → ℝ) :
    quad (delta f v) x=derivH f x (castPoint v) := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change quad (scale c (deltaTerm v m)++delta ts v) x=(c:ℝ)*jetTerm x (castPoint v) m+derivH ts x (castPoint v)
    rw [TernaryCriticalTail.quad_append,TernaryCriticalTail.quad_scaled,ih]
    cases m <;> simp [deltaTerm,quad,monQ,jetTerm,castPoint] <;> ring_nf <;> simp

theorem integral_direction (f : Objective 3) (h : ¬Function.Injective (jet f)) :
    ∃ v : Point 3,(∃ i,0<v i) ∧ jet f (rational v)=0 := by
  have hk : ¬∀ w : Weights, jet f w=0 → w=0 := fun hh =>
    h (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hh))
  push_neg at hk
  obtain ⟨w,hw,hn⟩ := hk
  let D := denominator w
  let v := integral w
  have eq : rational v=(D:ℚ) • w := by
    funext i; exact (integral_eq w i).trans (mul_comm ..)
  have hv : jet f (rational v)=0 := by rw [eq,map_smul,hw,smul_zero]
  have nz : v≠0 := by
    intro he; apply hn
    have hD : (D:ℚ)≠0 := by exact_mod_cast (denom_pos w).ne'
    have hz : (D:ℚ) • w=0 := by rw [← eq,he]; rfl
    exact (smul_eq_zero.mp hz).resolve_left hD
  by_cases hp : ∃ i,0<v i
  · exact ⟨v,hp,hv⟩
  · push_neg at hp
    have hex : ∃ i,v i<0 := by
      by_contra! ha
      exact nz (funext fun i => le_antisymm (hp i) (ha i))
    refine ⟨-v,by simpa using hex,?_⟩
    have he : rational (-v)= -rational v := by funext i; simp [rational]
    rw [he,map_neg,hv,neg_zero]

theorem terminates (f : Objective 3) (h : ¬Function.Injective (jet f)) : ∃ t,pass f t := by
  obtain ⟨v,hv,hj⟩ := integral_direction f h
  let g := delta f v
  have hq (x : Fin 3 → ℝ) : quad g x=0 := by
    rw [show g=delta f v from rfl,delta_quadratic]
    have hv' : ratVec (rational v)=castPoint v := by funext i; simp [ratVec,rational,castPoint]
    rw [← hv',← jet_value,hj,map_zero]
  have h0 (x : Fin 3 → ℝ) : form g x=0 := by
    unfold form
    apply List.sum_eq_zero; intro a ha
    obtain ⟨⟨c,m⟩,hm,rfl⟩ := List.mem_map.mp ha
    have low := delta_low f v (c,m) hm
    cases m <;> simp_all [monH,QuadraticPullback.Low]
  refine ⟨(v,linearCoeffs g,evaluate g 0),hv,TernaryUnitSearch.same_of_values _ _ (fun z => ?_)⟩
  let x := CubicOrthantReduction.intPoint z
  change evaluate g x=evaluate (linearPoly (linearCoeffs g) (evaluate g 0)) x
  rw [linear_eval]
  have he := decomposition g x
  rw [h0,hq,zero_add,zero_add,add_comm] at he
  have hl : linearR (linearCoeffs g) (castPoint x)=(dot (linearCoeffs g) (rational x):ℝ) := by
    simp [linearR,dot,rational,castPoint]
  rw [hl] at he
  exact_mod_cast he

def solve (f : Objective 3) (h : ¬Function.Injective (jet f)) : Answer (Point 3) :=
  run f (Encodable.choose (terminates f h))

theorem solve_correct (f : Objective 3) (h : ¬Function.Injective (jet f)) :
    Correct (evaluate f) nonneg (solve f h) :=
  run_correct f _ (Encodable.choose_spec (terminates f h))

end TernaryRadicalOptimizer

/-! Construct the integral lattice used by unit descent from arbitrary
invertible rational trace coordinates. The norm scale can always be positive. -/
namespace CubicTraceLattice
open NumberField CubicPolyhedra IntegerLineOptimizer TernaryLeading TernaryRationalZero
open TernaryAffineDescent TernaryNormTranslation TernaryConjugateAxes OneRecessionDirection
open IntegralUnitPeriod CubicFieldNormChart
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def integerBasis (hdeg : Module.finrank ℚ K=3) : Basis (Fin 3) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq
    ((Module.finrank_eq_card_basis (integralBasis K)).symm.trans hdeg))

/-- A single positive denominator realizes all three rational columns in
an integral basis, and the resulting integer matrix has nonzero determinant. -/
theorem realize (hdeg : Module.finrank ℚ K=3) (E : Weights ≃ₗ[ℚ] K) :
    ∃ (e : Basis (Fin 3) ℤ (𝓞 K)) (A : Mat 3) (D : ℕ),0<D ∧ A.det≠0 ∧
      ∀ x : Point 3, ((e.equivFun.symm (A.mulVec x):𝓞 K):K)=(D:ℚ) • E (rational x) := by
  classical
  let e := integerBasis (K:=K) hdeg
  let b := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) K e
  let lp := E.trans b.equivFun
  let M := LinearMap.toMatrix' lp.toLinearMap
  have action (x : Weights) : M.mulVec x=lp x := by
    rw [← Matrix.toLin'_apply]; exact DFunLike.congr_fun (Matrix.toLin'_toMatrix' _) x
  let D := ∏ j : Fin 3,denominator (fun i => M i j)
  have hD : 0<D := Finset.prod_pos (fun j _ => denom_pos _)
  have hDq : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
  have hdiv (j : Fin 3) : denominator (fun i => M i j)∣D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  choose t ht using hdiv
  let A : Mat 3 := fun i j => (t j:ℤ)*integral (fun i => M i j) i
  have col (i j : Fin 3) : (A i j:ℚ)=(D:ℚ)*M i j := by
    have hd := congrArg (fun k : ℕ => (k:ℚ)) (ht j)
    change _=_ at hd
    push_cast at hd
    change (((t j:ℤ)*integral (fun i => M i j) i:ℤ):ℚ)=_
    push_cast
    rw [integral_eq,hd]; ring
  have mat : (Int.castRingHom ℚ).mapMatrix A=(D:ℚ) • M := by ext i j; exact col i j
  have act (x : Weights) : ((Int.castRingHom ℚ).mapMatrix A).mulVec x=(D:ℚ) • lp x := by
    rw [mat,Matrix.smul_mulVec_assoc,action]
  have hinj : Function.Injective (((Int.castRingHom ℚ).mapMatrix A).mulVec) := by
    intro x y he; rw [act,act] at he
    exact lp.injective ((smul_right_injective _ hDq) he)
  have hA : A.det≠0 := by
    have hu := Matrix.mulVec_injective_iff_isUnit.mp hinj
    have hdet := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    intro hz; apply hdet; rw [← RingHom.map_det,hz,map_zero]
  refine ⟨e,A,D,hD,hA,fun x => ?_⟩
  apply b.equivFun.injective
  rw [map_smul]
  change b.equivFun _=(D:ℚ) • lp (rational x)
  rw [← act]
  funext i
  have hb := Basis.localizationLocalization_repr_algebraMap ℚ (nonZeroDivisors ℤ) K e
    (e.equivFun.symm (A.mulVec x)) i
  change b.repr _ i=_
  rw [hb]
  change ((e.equivFun (e.equivFun.symm (A.mulVec x)) i:ℤ):ℚ)=_
  rw [e.equivFun.apply_symm_apply]
  simp [Matrix.mulVec,dotProduct,rational]

end CubicTraceLattice

/-! A copositive ternary cubic with an interior, full-span singular point
cannot have a nonzero totally real trace norm. -/
namespace CubicCriticalSignature
open NumberField CubicPolyhedra TernaryLeading TernarySecondOrder TernaryRationalZero
open TernaryConjugateAxes TernaryAffineDescent CubicFieldQuadraticJet Topology Filter

theorem real_product (f : Objective 3) (u v w : Fin 3 → ℝ)
    (hu : ∀ z,J f u z=0) (hv : ∀ z,J f v z=0) (hw : ∀ z,J f w z=0) (a b c : ℝ) :
    form f (a • u+b • v+c • w)=a*b*c*form f (u+v+w) := by
  have vanish (y : Fin 3 → ℝ) (h : J f y y=0) : H f y=0 := by
    rw [diagonal] at h; exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have h := expand f 1 1 1 u v w
  simp only [hu,hv,hw,vanish _ (hu u),vanish _ (hv v),vanish _ (hw w),one_smul] at h
  simp only [← H_real,expand,hu,hv,hw,vanish _ (hu u),vanish _ (hv v),vanish _ (hw w)]
  simp at h; simp [h]

theorem interior_coefficient (f : Objective 3) (hc : copositive f) (u v w : Fin 3 → ℝ)
    (hp : ∀ i,0<u i) (hu : ∀ z,J f u z=0) (hv : ∀ z,J f v z=0)
    (hw : ∀ z,J f w z=0) : form f (u+v+w)=0 := by
  have localPos (s : ℝ) : ∀ᶠ t : ℝ in 𝓝 0,∀ i,0≤(u+t • v+(s*t) • w) i := by
    apply Filter.eventually_all.2; intro i
    have cont : Continuous (fun t : ℝ => u i+t*v i+s*t*w i) := by fun_prop
    filter_upwards [cont.continuousAt.eventually (lt_mem_nhds (by simpa using hp i))] with t ht
    exact ht.le
  have ev := (localPos 1).and (localPos (-1))
  obtain ⟨t,⟨h₁,h₂⟩,ht⟩ := (ev.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ)∈𝓝[>] 0)).exists
  have p := hc _ h₁
  have q := hc _ h₂
  have eq (s : ℝ) := real_product f u v w hu hv hw 1 t (s*t)
  simp only [one_smul,one_mul] at eq
  rw [eq] at p q
  have ht' : 0<t^2 := sq_pos_of_pos ht
  apply le_antisymm
  · apply nonpos_of_mul_nonpos_right (a:=t^2) _ ht'
    nlinarith only [q]
  · apply nonneg_of_mul_nonneg_right (a:=t^2) _ ht'
    nlinarith only [p]

variable {F : IntermediateField ℚ ℝ} [NumberField F]

theorem nonreal (f : Objective 3) (hc : copositive f) (b : Basis (Fin 3) ℚ F)
    (hdeg : Module.finrank ℚ F=3) (hpos : ∀ i,0<(b i:ℝ))
    (hs : ∀ y,derivH f (fun i => (b i:ℝ)) (ratVec y)=0)
    (hk : H f (fun i => Algebra.trace ℚ F (b i)) ≠ 0) :
    ∃ τ : F →+* ℂ,¬ComplexEmbedding.IsReal τ := by
  classical
  by_contra! allReal
  let inc : F →+* ℝ := F.subtype
  let base := Complex.ofRealHom.comp inc
  have hcard : Fintype.card (F →+* ℂ)=3 := (Embeddings.card _ _).trans hdeg
  let e₀ := (Fintype.equivFinOfCardEq hcard).symm
  let e := (Equiv.swap (0:Fin 3) (e₀.symm base)).trans e₀
  have hbase : e 0=base := by simp [e]
  let φ (j : Fin 3) := (allReal (e j)).embedding
  let v (j : Fin 3) (i : Fin 3) := φ j (b i)
  have vi (i : Fin 3) : v 0 i=(b i:ℝ) := by
    apply Complex.ofReal_injective
    change ((allReal (e 0)).embedding (b i):ℂ)=_
    rw [ComplexEmbedding.IsReal.coe_embedding_apply,hbase]; rfl
  have map_axis (e' : F →+* ℝ) (i : Fin 3) :
      (fun k => e' (axis (R:=F) i k))=axis i := by
    funext k; by_cases hk : k=i <;> simp [axis,hk]
  have hj (j : Fin 3) : J f (b : Fin 3 → F) (axis j)=0 := by
    apply inc.injective
    rw [mapJ,map_axis inc j,map_zero,J_real]
    have he : axis (R:=ℝ) j=ratVec (axis (R:=ℚ) j) := by funext k; by_cases hk : k=j <;> simp [axis,ratVec,hk]
    rw [he]; exact hs _
  have zeros (j : Fin 3) (y : Fin 3 → ℝ) : J f (v j) y=0 := by
    rw [linear_jet]; apply Finset.sum_eq_zero; intro i _
    have h := mapJ (φ j) f (b : Fin 3 → F) (axis i)
    rw [hj,map_zero,map_axis (φ j) i] at h
    exact mul_eq_zero_of_right _ h.symm
  have zero := interior_coefficient f hc (v 0) (v 1) (v 2) (fun i => (vi i).symm ▸ hpos i) (zeros 0) (zeros 1) (zeros 2)
  have coord (i : Fin 3) : (Algebra.trace ℚ F (b i):ℝ)=(v 0+v 1+v 2) i := by
    apply Complex.ofReal_injective
    have ht := trace_eq_sum_embeddings ℂ (K:=ℚ) (x:=b i)
    let e' := e.trans RingHom.equivRatAlgHom
    rw [← e'.sum_comp (fun g : F →ₐ[ℚ] ℂ => g (b i)),Fin.sum_univ_three] at ht
    simpa [v,φ,e',Complex.ofReal_add] using ht
  apply hk
  apply (Rat.castHom ℝ).injective
  rw [mapH,map_zero,H_real]
  exact (funext coord) ▸ zero

end CubicCriticalSignature

/-! Recover both orthant conditions of the number-field optimizer from a
copositive leading form and an interior zero of that form. -/
namespace CubicTraceGeometry
open NumberField CubicPolyhedra IntegerLineOptimizer TernaryLeading TernarySecondOrder
open TernaryRationalZero TernaryAffineDescent CubicFieldQuadraticJet OneRecessionDirection
open TernaryNormTranslation CubicFieldNormChart CubicEmbeddingPresentation TernaryUnitDescent
open IntegralUnitPeriod TernaryConjugateAxes
open scoped NumberField

theorem extend_cubic (f : Objective 3) (G : (Fin 3 → ℝ) → ℝ) (hG : Continuous G)
    (scaleG : ∀ a x,G (a • x)=a^3*G x) (onZ : ∀ w : Point 3,form f (castPoint w)=G (castPoint w)) :
    ∀ x,form f x=G x := by
  have hd : DenseRange (fun q : Weights => ratVec q) := DenseRange.piMap (fun _ => Rat.denseRange_cast)
  apply congrFun (hd.equalizer (form_cont f) hG ?_)
  funext q
  let D := denominator q
  let W := integral q
  have hD : (D:ℝ)≠0 := by exact_mod_cast (denom_pos q).ne'
  have he : castPoint W=(D:ℝ) • ratVec q := by
    funext i; change (W i:ℝ)=(D:ℝ)*(q i:ℝ); rw [mul_comm]; exact_mod_cast integral_eq q i
  have h := onZ W
  rw [he,show form f ((D:ℝ) • ratVec q)=(D:ℝ)^3*form f (ratVec q) from form_scale ..,scaleG] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hD) h

variable {K : Type*} [Field K] [NumberField K]

theorem presentation (f : Objective 3) (hc : copositive f) (d : Fin 3 → ℝ)
    (hd : ∀ i,0<d i) (hz : form f d=0) (deg : Module.finrank ℚ K=3)
    (e : Basis (Fin 3) ℤ (𝓞 K)) (σ : K →+* ℝ) (τ : K →+* ℂ) (nt : ¬ComplexEmbedding.IsReal τ)
    (A : Mat 3) (hA : A.det≠0) (k : ℚ) (hk : 0<k)
    (hn : ∀ x : Point 3,evaluate (homogeneous f) x=k*Algebra.norm ℚ ((e.equivFun.symm (A.mulVec x):𝓞 K):K)) :
    Nonempty (Presentation K f) := by
  classical
  let M := CubicFieldExpansion.observations e σ τ A
  have Mcont := M.continuous_of_finiteDimensional
  let G := fun x => (k:ℝ)*(M x).1*Complex.normSq (M x).2
  have factor : ∀ x,form f x=G x := by
    apply extend_cubic f G
    · exact (continuous_const.mul (continuous_fst.comp Mcont)).mul (Complex.continuous_normSq.comp (continuous_snd.comp Mcont))
    · intro a x; simp [G,map_smul,Complex.normSq_mul,Complex.normSq_ofReal]; ring
    · intro x
      have h := (homogeneous_spec f).2 x
      rw [hn,Rat.cast_mul,field_norm σ τ deg nt] at h
      have hi : realImage A (castPoint x)=(fun i => (A.mulVec x i:ℝ)) := by
        funext i; simp [realImage,Matrix.mulVec,dotProduct,castPoint]
      change form f (castPoint x)=(k:ℝ)*obs e σ (realImage A (castPoint x))*Complex.normSq (obs e τ (realImage A (castPoint x)))
      rw [hi,obs_integral,obs_integral]; linarith only [h]
  have injA : Function.Injective A.mulVec := by
    intro x y h
    have z : (x-y)=0 := by
      have eq := congrArg (fun v => A.adjugate.mulVec v) h
      simp only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,Matrix.one_mulVec] at eq
      exact sub_eq_zero.mpr (smul_right_injective _ hA eq)
    exact sub_eq_zero.mp z
  have pos (j : Fin 3) : 0<weight e σ A j := by
    let u : Point 3 := Pi.single j 1
    have nzu : u≠0 := by intro he; have h := congrFun he j; simp [u] at h
    have nzv : A.mulVec u≠0 := fun h => nzu (injA (h.trans (Matrix.mulVec_zero _).symm))
    let z : 𝓞 K := e.equivFun.symm (A.mulVec u)
    have nzz : z≠0 := fun h => nzv (by change e.equivFun.symm (A.mulVec u)=0 at h; simpa only [e.equivFun.apply_symm_apply,map_zero] using congrArg e.equivFun h)
    have nz : (z:K)≠0 := by exact_mod_cast nzz
    have he := (homogeneous_spec f).2 u
    have nn := hc (castPoint u) (fun i => by by_cases eq : i=j <;> simp [castPoint,u,Pi.single_apply,eq])
    rw [hn,Rat.cast_mul,field_norm σ τ deg nt] at he
    change (k:ℝ)*(σ (z:K)*Complex.normSq (τ (z:K)))=_ at he
    have hpos := Complex.normSq_pos.mpr ((map_ne_zero τ).2 nz)
    have sz := (map_ne_zero σ).2 nz
    have nonneg := nonneg_of_mul_nonneg_right (he.symm ▸ nn) (show (0:ℝ)<k by exact_mod_cast hk)
    have sp := lt_of_le_of_ne (nonneg_of_mul_nonneg_left nonneg hpos) sz.symm
    have wh := real_weights e σ A (castPoint u)
    have imageEq : realImage A (castPoint u)=(fun i => (A.mulVec u i:ℝ)) := by
      funext i; simp [realImage,Matrix.mulVec,dotProduct,castPoint]
    rw [imageEq,obs_integral] at wh
    change 0<σ ((e.equivFun.symm (A.mulVec u):𝓞 K):K) at sp
    rw [wh] at sp; simpa [castPoint,u,Pi.single_apply,ite_mul] using sp
  have realpos {x : Fin 3 → ℝ} (hnn : ∀ i,0≤x i) (nne : x≠0) : 0<(M x).1 := by
    change 0<obs e σ (realImage A x)
    rw [real_weights]
    obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by simpa [funext_iff] using nne
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hnn _) (pos _).le)
      ⟨i,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (hnn _) hi.symm) (pos _)⟩
  have dne : d≠0 := fun h => (hd 0).ne' (congrFun h 0)
  have sd := realpos (fun i => (hd i).le) dne
  have td : (M d).2=0 := by
    rw [factor] at hz
    change (k:ℝ)*(M d).1*Complex.normSq (M d).2=0 at hz
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by exact_mod_cast hk.ne') sd.ne'))
  have inj : Function.Injective M := by
    intro x y h
    have eq := separation σ τ deg nt e h
    let B := (Int.castRingHom ℝ).mapMatrix A
    have hb : B.det≠0 := by rw [show B.det=(A.det:ℝ) from ((Int.castRingHom ℝ).map_det A).symm]; exact_mod_cast hA
    exact Matrix.mulVec_injective_of_isUnit (B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hb)) eq
  refine ⟨⟨deg,e,σ,τ,nt,A,hA,k,hk,hn,pos,?_⟩⟩
  intro x hx hne ht
  let a := (M x).1/(M d).1
  have ap : 0<a := div_pos (realpos hx hne) sd
  have eq : x=a • d := by
    apply inj
    rw [map_smul]; apply Prod.ext
    · change _=a*(M d).1; dsimp [a]; field_simp
    · change (M x).2=a • (M d).2; rw [td,smul_zero]; exact ht
  exact fun i => eq ▸ mul_pos ap (hd i)

end CubicTraceGeometry

/-! Exhaustion of the copositive rank-three branches. -/
namespace TernaryExhaustion
open CubicPolyhedra IntegerLineOptimizer TernaryLeading TernarySecondOrder TernarySlices
open TernaryRationalZero TernaryAffineDescent TernaryCriticalTail TernaryConjugateAxes
open CubicFieldQuadraticJet TernaryNormTranslation CubicEmbeddingPresentation
open CubicOrthantReduction QuadraticPullback NumberField

abbrev Trial := Sum Unit (Sum TernaryRadicalOptimizer.Trial ThreeRecessionDirections.Trial)

def accept (f : Objective 3) : Trial → Prop
  | .inl _ => TernaryCubicOptimizer.same f (quadraticPart f)=true
  | .inr (.inl r) => TernaryRadicalOptimizer.pass f r
  | .inr (.inr c) => ThreeRecessionDirections.pass f c

instance (f : Objective 3) (t : Trial) : Decidable (accept f t) := by
  rcases t with t|t|t <;> unfold accept <;> infer_instance

def run (f : Objective 3) (hc : copositive f) : (z : Trial) → accept f z → Answer (Point 3)
  | .inl _,_ => TernaryQuadratic.inThree (quadraticPart f)
  | .inr (.inl r),_ => TernaryRadicalOptimizer.run f r
  | .inr (.inr c),h => ThreeRecessionDirections.run f hc c h

theorem run_correct (f : Objective 3) (hc : copositive f) (z : Trial) (h : accept f z) :
    Correct (evaluate f) nonneg (run f hc z h) := by
  rcases z with t|r|c
  · have he := funext (TernaryCubicOptimizer.same_eval h)
    rw [he]
    exact TernaryQuadratic.inThree_correct _ (quadraticPart_low _)
  · exact TernaryRadicalOptimizer.run_correct f r h
  · exact ThreeRecessionDirections.run_correct f hc c h

theorem highPart (f : Objective 3) (x : Point 3) :
    evaluate f x=evaluate (quadraticPart f) x+H f (rational x) := by
  induction f with
  | nil => simp [evaluate,quadraticPart,H]
  | cons p f ih =>
    obtain ⟨a,m⟩ := p
    change a*m.eval x+evaluate f x= _+(a*mon (rational x) m+H f (rational x))
    rw [ih]; cases m <;> simp [quadraticPart,keep,mon,Monomial.eval,evaluate,rational] <;> ring

theorem norm_branch (f : Objective 3) (hc : copositive f) (d : Fin 3 → ℝ)
    (hd : ∀ i,0<d i) (h₀ : d 0=1) (hz : form f d=0)
    (hi : ∀ q : Weights,linearR q d=0 → q=0)
    (hs : ∀ v,derivH f d (ratVec v)=0) (hr : Function.Injective (jet f)) :
    ∃ z,accept f z := by
  classical
  obtain ⟨F,hF,b,hb,bj,norm⟩ := from_critical_direction f d h₀ hi hs hr
  letI : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by rw [hF]; decide)
  letI : NumberField F := {}
  let κ := H f (fun i => Algebra.trace ℚ F (b i))
  let T := traceMap (b : Fin 3 → F)
  let E := (LinearEquiv.ofBijective T (trace_bijective b hF)).symm
  have factor (x : Weights) : H f x=κ*Algebra.norm ℚ (E x) := by
    have he : traceCoordinates (b : Fin 3 → F) (E x)=x := E.symm_apply_apply x
    exact (congrArg (H f) he).symm.trans (norm (E x))
  by_cases hk : κ=0
  · refine ⟨.inl (),TernaryUnitSearch.same_of_values _ _ (fun z => ?_)⟩
    rw [highPart f,factor,hk,zero_mul,add_zero]
  have he : (fun i => (b i:ℝ))=d := funext hb
  obtain ⟨τ,hτ⟩ := CubicCriticalSignature.nonreal f hc b hF (fun i => (hb i).symm ▸ hd i) (he ▸ hs) hk
  let E' := E.trans (LinearEquiv.smulOfNeZero ℚ F κ hk)
  obtain ⟨e,A,D,hD,hA,lattice⟩ := CubicTraceLattice.realize hF E'
  let k := 1/((D:ℚ)^3*κ^2)
  have hp : 0<k := one_div_pos.mpr (mul_pos (pow_pos (by exact_mod_cast hD) _) (sq_pos_of_ne_zero hk))
  have normeq (x : Point 3) : evaluate (homogeneous f) x=k*Algebra.norm ℚ ((e.equivFun.symm (A.mulVec x):𝓞 F):F) := by
    have eval : evaluate (homogeneous f) x=H f (rational x) := by
      apply (Rat.castHom ℝ).injective; rw [mapH,H_real]
      exact (homogeneous_spec f).2 x
    rw [eval,factor,lattice]
    change _=k*Algebra.norm ℚ ((D:ℚ) • (κ • E (rational x)))
    simp only [Algebra.smul_def,map_mul,Algebra.norm_algebraMap,hF]
    dsimp [k]; field_simp; ring
  obtain ⟨P⟩ := CubicTraceGeometry.presentation f hc d hd hz hF e F.subtype τ hτ A hA k hp normeq
  obtain ⟨t,ht⟩ := (ThreeRecessionDirections.field_ready f P).2
  exact ⟨.inr (.inr t),ht⟩

theorem terminates (f : Objective 3) (hc : copositive f) : ∃ z,accept f z := by
  by_cases hrad : Function.Injective (jet f)
  swap
  · obtain ⟨t,ht⟩ := TernaryRadicalOptimizer.terminates f hrad; exact ⟨.inr (.inl t),ht⟩
  by_cases rat : rationalWitness f
  · obtain ⟨t,ht⟩ := (ThreeRecessionDirections.rational_ready f hc rat).2
    exact ⟨.inr (.inr t),ht⟩
  unfold rationalWitness at rat
  push_neg at rat
  obtain ⟨⟨x,hx⟩,none⟩ := rat
  have indep (q : Weights) (h : linearR q x=0) : q=0 := by
    by_contra nq
    obtain ⟨v,hv⟩ := TernaryPlaneClassification.dependent_witness f hc hx nq h
    exact none v hv
  have pos (i) : 0<x i := by
    apply lt_of_le_of_ne (hx.1.1 i).1
    intro hz
    obtain ⟨v,hv⟩ := TernaryPlaneClassification.boundary_witness f hc hx hz.symm
    exact none v hv
  let a := (x 0)⁻¹
  have ap : 0<a := inv_pos.mpr (pos 0)
  let d := a • x
  have h₀ : d 0=1 := inv_mul_cancel₀ (pos 0).ne'
  apply norm_branch f hc d (fun i => mul_pos ap (pos i)) h₀
  · change form f (fun i => a*x i)=0; rw [form_scale,hx.2.1,mul_zero]
  · intro q h; apply indep q
    have hom : linearR q d=a*linearR q x := by simp [linearR,d,Finset.mul_sum,mul_left_comm]
    exact (mul_eq_zero.mp (hom.symm.trans h)).resolve_left ap.ne'
  · intro v
    have homogeneousJ : ∀ g : Objective 3, derivH g d (ratVec v)=a^2*derivH g x (ratVec v) := by
      intro g; induction g with
      | nil => simp [derivH]
      | cons p g ih =>
        obtain ⟨c,m⟩ := p
        change (c:ℝ)*jetTerm d _ m+derivH g d _=a^2*((c:ℝ)*jetTerm x _ m+derivH g x _)
        rw [ih]; cases m <;> simp [jetTerm,d] <;> ring
    rw [homogeneousJ,hx.2.2.1,mul_zero]
  · exact hrad

end TernaryExhaustion

/-! The original H-polyhedron entry point at recession rank at most three. -/
namespace RankThreeMinimum
open CubicPolyhedra IntegerLineOptimizer RationalProjection TernarySlices TernarySecondOrder
open CubicOrthantReduction IntegerMonoidCover

def classified (f : Objective 3) : Answer (Point 3) :=
  if h : TernaryLeadingDecision.test f=true then
    let hc := (TernaryLeadingDecision.test_correct f).1 h
    let complete := TernaryExhaustion.terminates f hc
    TernaryExhaustion.run f hc _ (Encodable.choose_spec complete)
  else .unbounded

theorem classified_correct (f : Objective 3) : Correct (evaluate f) nonneg (classified f) := by
  unfold classified; split
  · exact TernaryExhaustion.run_correct ..
  · rename_i h
    have nc : ¬copositive f := fun hc => h ((TernaryLeadingDecision.test_correct f).2 hc)
    unfold copositive at nc; push_neg at nc
    obtain ⟨x,hx,hn⟩ := nc
    let m := max (x 0) (max (x 1) (x 2))
    have mx (i : Fin 3) : x i ≤ m := by
      refine Fin.cases (le_max_left ..) (Fin.cases (le_trans (le_max_left ..) (le_max_right ..))
        (Fin.cases (le_trans (le_max_right ..) (le_max_right ..)) (fun k => k.elim0))) i
    have mp : 0 < m := by
      by_contra! hm
      have hz : x=0 := funext (fun i => le_antisymm ((mx i).trans hm) (hx i))
      have h₀ := TernaryLeading.form_scale f x 0
      simp at h₀; change TernaryLeading.form f 0=0 at h₀
      rw [hz,h₀] at hn; exact hn.false
    let u := fun i => x i/m
    have face : TernaryLeading.face u := by
      refine ⟨fun i => ⟨div_nonneg (hx i) mp.le,(div_le_one mp).2 (mx i)⟩,?_⟩
      obtain e|e := max_choice (x 0) (max (x 1) (x 2))
      · exact ⟨0,(div_eq_one_iff_eq mp.ne').2 e.symm⟩
      · obtain t|t := max_choice (x 1) (x 2)
        · exact ⟨1,(div_eq_one_iff_eq mp.ne').2 (e.trans t).symm⟩
        · exact ⟨2,(div_eq_one_iff_eq mp.ne').2 (e.trans t).symm⟩
    have hu : TernaryLeading.form f u<0 := by
      have eq : u=fun i => m⁻¹*x i := by funext i; simp [u,div_eq_inv_mul]
      rw [eq,TernaryLeading.form_scale]; exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr mp) _) hn
    obtain ⟨D,hD⟩ := TernaryCoercive.negative_exists f face hu
    exact TernaryCoercive.negative_correct f hD

/-- Use the previously verified direct algorithms before the general sign projection. -/
def smallDirections : List (Point 3) := [![1,0,0],![0,1,0],![0,0,1],1]
def ternary (f : Objective 3) : Answer (Point 3) :=
  match TernaryCubicOptimizer.onRaw f 1 smallDirections with
  | some answer => answer
  | none => classified f

theorem ternary_correct (f : Objective 3) : Correct (evaluate f) nonneg (ternary f) := by
  unfold ternary; split
  · exact TernaryCubicOptimizer.onRaw_sound f 1 smallDirections ‹_›
  · exact classified_correct f

def localSolve : (k : ℕ) → Objective k → Answer (Fin k → ℕ)
  | 3,f => transport TernaryQuadratic.toNatPoint (ternary f)
  | k,f => TernaryQuadratic.binaryRun k f

theorem local_correct (k : ℕ) (f : Objective k) (h : k≤3) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (localSolve k f) := by
  match k with
  | 0 | 1 | 2 => exact TernaryQuadratic.binaryRun_correct _ (by decide) f
  | 3 => exact TernaryQuadratic.toNat_correct _ (ternary_correct _)
  | k+4 => omega

def collection {n : ℕ} (f : Objective n) : List (Cell n) → Answer (Point n)
  | [] => .empty
  | c::cs => merge (evaluate f) (transport (param c.anchor c.rays) (localSolve _ (pullback c f))) (collection f cs)

theorem collection_correct {n : ℕ} (f : Objective n) (cs : List (Cell n))
    (h : ∀ c∈cs,c.rays.length≤3) :
    Correct (evaluate f) (fun x => ∃ c∈cs,c.contains x) (collection f cs) := by
  induction cs with
  | nil => simp [collection,Correct]
  | cons c cs ih =>
    have hl : Correct (evaluate f) (fun x => c.contains x)
        (transport (param c.anchor c.rays) (localSolve _ (pullback c f))) := by
      apply transport_correct (D:=fun _ => True)
      · simpa only [pullback_eval] using local_correct _ (pullback c f) (h c List.mem_cons_self)
      · intro x; simp [Cell.contains]
    convert merge_correct hl (ih (fun d hd => h d (List.mem_cons_of_mem _ hd))) using 2
    simp [List.mem_cons,or_and_right,exists_or]

def solve {n : ℕ} (f : Objective n) (A : HPoly n) := collection f (cover A)

theorem solve_correct {n : ℕ} (f : Objective n) (A : HPoly n) (h : OneRecessionDirection.rank A≤3) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve f A) := by
  simpa only [solve,← (cover_correct A).2] using
    collection_correct f (cover A) (fun c hc => ((cover_correct A).1 c hc).2.2.2.trans h)

def checkedSolve {n : ℕ} (f : Objective n) (A : HPoly n) : Option (Answer (Point n)) :=
  if (cover A).all (fun c => decide (c.rays.length≤3)) then some (solve f A) else none

theorem checkedSolve_sound {n : ℕ} (f : Objective n) (A : HPoly n) {a}
    (h : checkedSolve f A=some a) : Correct (evaluate f) (fun x => inPoly A (rational x)) a := by
  unfold checkedSolve at h; split at h
  · cases h
    simpa only [solve,← (cover_correct A).2] using collection_correct f (cover A)
      (fun c hc => of_decide_eq_true (List.all_eq_true.mp ‹_› c hc))
  · cases h

theorem checkedSolve_complete {n : ℕ} (f : Objective n) (A : HPoly n)
    (h : OneRecessionDirection.rank A≤3) : checkedSolve f A=some (solve f A) := by
  apply if_pos; apply List.all_eq_true.mpr
  intro c hc; exact decide_eq_true (((cover_correct A).1 c hc).2.2.2.trans h)

def strictlyPositive {n : ℕ} (f : Objective n) (A : HPoly n) : Bool :=
  match solve f A with
  | .empty => true
  | .unbounded => false
  | .minimum x => decide (0<evaluate f x)

theorem strictlyPositive_correct {n : ℕ} (f : Objective n) (A : HPoly n)
    (h : OneRecessionDirection.rank A≤3) :
    strictlyPositive f A=true ↔ ∀ x,inPoly A (rational x) → 0<evaluate f x := by
  have corr := solve_correct f A h
  unfold strictlyPositive
  cases eq : solve f A with
  | empty =>
    rw [eq] at corr; exact ⟨fun _ x hx => False.elim (corr x hx),fun _ => rfl⟩
  | unbounded =>
    rw [eq] at corr
    obtain ⟨x,hx,hn⟩ := corr 0
    simp [show ¬(∀ x,inPoly A (rational x) → 0<evaluate f x) from fun t => (t x hx).asymm hn]
  | minimum x =>
    rw [eq] at corr; rw [decide_eq_true_eq]
    exact ⟨fun pos y hy => pos.trans_le (corr.2 y hy),fun pos => pos x corr.1⟩

end RankThreeMinimum
