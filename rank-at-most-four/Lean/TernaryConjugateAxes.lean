import TernaryCriticalField
import CubicEmbeddingPresentation

/-! A full-span singular direction without a rational radical gives the
leading polynomial a field-norm identity in trace coordinates. -/
namespace TernaryConjugateAxes
open CubicPolyhedra TernaryRationalZero TernaryLeading TernaryAffineDescent CubicFieldQuadraticJet
open NumberField
variable {R : Type*} [Field R] [CharZero R]

def mon (v : Fin 3 → R) : Monomial 3 → R
  | .cubic i j k => v i*v j*v k
  | _ => 0
def derivativeMon (v u : Fin 3 → R) : Monomial 3 → R
  | .cubic i j k => u i*v j*v k+v i*u j*v k+v i*v j*u k
  | _ => 0
def mixedMon (u v w : Fin 3 → R) : Monomial 3 → R
  | .cubic i j k => u i*v j*w k+u i*w j*v k+v i*u j*w k+v i*w j*u k+w i*u j*v k+w i*v j*u k
  | _ => 0

noncomputable def H (g : Objective 3) (v : Fin 3 → R) := (g.map fun p => (p.1:R)*mon v p.2).sum
noncomputable def J (g : Objective 3) (v u : Fin 3 → R) := (g.map fun p => (p.1:R)*derivativeMon v u p.2).sum
noncomputable def mixed (g : Objective 3) (u v w : Fin 3 → R) := (g.map fun p => (p.1:R)*mixedMon u v w p.2).sum

theorem expand (g : Objective 3) (a b c : R) (u v w : Fin 3 → R) :
    H g (a • u+b • v+c • w)=a^3*H g u+b^3*H g v+c^3*H g w+
      a^2*b*J g u v+a^2*c*J g u w+b^2*a*J g v u+b^2*c*J g v w+c^2*a*J g w u+c^2*b*J g w v+
      a*b*c*mixed g u v w := by
  induction g with
  | nil => simp [H,J,mixed]
  | cons t ts ih =>
    obtain ⟨q,m⟩ := t
    simp only [H,J,mixed,List.map_cons,List.sum_cons]
    change _*mon _ m+H ts _=_
    rw [ih]
    cases m <;> simp [mon,derivativeMon,mixedMon,H,J,mixed] <;> ring

theorem diagonal (g : Objective 3) (v : Fin 3 → R) : J g v v=3*H g v := by
  induction g with
  | nil => simp [H,J]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t; change _*derivativeMon v v m+J ts v v=3*(_*mon v m+H ts v)
    rw [ih]; cases m <;> simp [mon,derivativeMon] <;> ring

def axis (i : Fin 3) : Fin 3 → R := fun j => if j=i then 1 else 0

set_option maxHeartbeats 1800000 in
theorem linear_jet (g : Objective 3) (v z : Fin 3 → R) : J g v z=∑ i,z i*J g v (axis i) := by
  induction g with
  | nil => simp [J]
  | cons t ts ih =>
    obtain ⟨q,m⟩ := t
    simp only [J,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib]
    change _+J ts v z=_+_
    rw [ih]; congr 1
    cases m with
    | cubic i j k =>
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [derivativeMon,axis,Fin.sum_univ_three] <;> ring
    | _ => simp [derivativeMon]

theorem product (g : Objective 3) (u v w : Fin 3 → ℂ)
    (hu : ∀ x,J g u x=0) (hv : ∀ x,J g v x=0) (hw : ∀ x,J g w x=0) (a b c : ℂ) :
    H g (a • u+b • v+c • w)=a*b*c*H g (u+v+w) := by
  have vanish (y : Fin 3 → ℂ) (h : J g y y=0) : H g y=0 := by
    rw [diagonal] at h; exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have h := expand g 1 1 1 u v w
  simp only [hu,hv,hw,vanish _ (hu u),vanish _ (hv v),vanish _ (hw w),one_smul] at h
  simp only [expand,hu,hv,hw,vanish _ (hu u),vanish _ (hv v),vanish _ (hw w)]
  simp at h; simp [h]

variable {S : Type*} [Field S] [CharZero S]
theorem mapH (φ : R →+* S) (g : Objective 3) (v : Fin 3 → R) :
    φ (H g v)=H g (fun i => φ (v i)) := by
  induction g with
  | nil => simp [H]
  | cons t ts ih =>
    obtain ⟨q,m⟩ := t
    change φ ((q:R)*mon v m+H ts v)=_+H ts _
    rw [map_add,map_mul,ih,map_ratCast]; cases m <;> simp [mon]

theorem mapJ (φ : R →+* S) (g : Objective 3) (v u : Fin 3 → R) :
    φ (J g v u)=J g (fun i => φ (v i)) (fun i => φ (u i)) := by
  induction g with
  | nil => simp [J]
  | cons t ts ih =>
    obtain ⟨q,m⟩ := t
    change φ ((q:R)*derivativeMon v u m+J ts v u)=_+J ts _ _
    rw [map_add,map_mul,ih,map_ratCast]; cases m <;> simp [derivativeMon]

theorem H_real (g : Objective 3) (v : Fin 3 → ℝ) : H g v=form g v := by
  induction g with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨q,m⟩ := t
    change (q:ℝ)*mon v m+H ts v=(q:ℝ)*monH m v+form ts v
    rw [ih]; cases m <;> rfl

theorem J_real (g : Objective 3) (v u : Fin 3 → ℝ) : J g v u=derivH g v u := by
  induction g with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨q,m⟩ := t
    change (q:ℝ)*derivativeMon v u m+J ts v u=(q:ℝ)*jetTerm v u m+derivH ts v u
    rw [ih]; cases m <;> rfl

variable {F : Type*} [Field F] [NumberField F]

noncomputable def traceCoordinates (b : Fin 3 → F) (z : F) : Weights := fun i => Algebra.trace ℚ F (z*b i)

theorem trace_norm (g : Objective 3) (b : Fin 3 → F) (hdeg : Module.finrank ℚ F=3)
    (hb : ∀ j,J g b (axis j)=0) (z : F) :
    H g (traceCoordinates b z)=H g (traceCoordinates b 1)*Algebra.norm ℚ z := by
  classical
  have hc : Fintype.card (F →ₐ[ℚ] ℂ)=3 := by
    rw [← Fintype.card_congr (RingHom.equivRatAlgHom : (F →+* ℂ) ≃ (F →ₐ[ℚ] ℂ)),Embeddings.card,hdeg]
  let e := Fintype.equivFinOfCardEq hc |>.symm
  let v (j : Fin 3) : Fin 3 → ℂ := fun i => e j (b i)
  have zero (j : Fin 3) (y : Fin 3 → ℂ) : J g (v j) y=0 := by
    rw [linear_jet]; apply Finset.sum_eq_zero; intro i _
    have h := mapJ (e j).toRingHom g b (axis i)
    rw [hb,map_zero] at h
    have he : (fun k => (e j).toRingHom (axis (R:=F) i k))=axis i := by funext k; by_cases hk : k=i <;> simp [axis,hk]
    rw [he] at h; exact mul_eq_zero_of_right _ h.symm
  have coords (a : F) :
      (fun j => (traceCoordinates b a j:ℂ))=(e 0 a) • v 0+(e 1 a) • v 1+(e 2 a) • v 2 := by
    funext j
    have h := trace_eq_sum_embeddings ℂ (K:=ℚ) (x:=a*b j)
    rw [← e.sum_comp (fun φ : F →ₐ[ℚ] ℂ => φ (a*b j)),Fin.sum_univ_three] at h
    simpa [v,traceCoordinates] using h
  have hN := Algebra.norm_eq_prod_embeddings ℚ ℂ z
  rw [← e.prod_comp (fun φ : F →ₐ[ℚ] ℂ => φ z),Fin.prod_univ_three] at hN
  apply (algebraMap ℚ ℂ).injective
  rw [map_mul,mapH,mapH]
  change H g (fun i => (traceCoordinates b z i:ℂ))=H g (fun i => (traceCoordinates b 1 i:ℂ))*(Algebra.norm ℚ z:ℂ)
  rw [coords,coords]; simp only [map_one,one_smul]
  rw [product g _ _ _ (zero 0) (zero 1) (zero 2),← hN,mul_comm]; rfl

noncomputable def traceMap (b : Fin 3 → F) : F →ₗ[ℚ] Weights where
  toFun := traceCoordinates b
  map_add' y z := by funext i; simp [traceCoordinates,add_mul,map_add]
  map_smul' a y := by funext i; simp [traceCoordinates,smul_mul_assoc]

theorem trace_bijective (b : Basis (Fin 3) ℚ F) (hdeg : Module.finrank ℚ F=3) :
    Function.Bijective (traceMap (b : Fin 3 → F)) := by
  let T := traceMap (b : Fin 3 → F)
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro z hz; by_contra h
    have he (i : Fin 3) : Algebra.trace ℚ F (z*b i)=0 := congrFun hz i
    have ht (y : F) : Algebra.trace ℚ F (z*y)=0 := by
      rw [← b.sum_repr y]; simp [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,he]
    have hh := ht z⁻¹
    rw [mul_inv_cancel₀ h] at hh
    have one := Algebra.trace_algebraMap (S:=F) (1:ℚ)
    rw [map_one,hdeg] at one; rw [one] at hh; norm_num at hh
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℚ F=Module.finrank ℚ Weights by simp [hdeg,Weights])).mp hi⟩

/-- All input conditions concern the actual leading cubic and its direction;
the intermediate field, its basis, and the bijective rational trace
coordinates are conclusions. -/
theorem from_critical_direction (g : Objective 3) (d : Fin 3 → ℝ) (h₀ : d 0=1)
    (indep : ∀ w : Weights,linearR w d=0 → w=0)
    (singular : ∀ v,derivH g d (ratVec v)=0) (radical : Function.Injective (jet g)) :
    ∃ F : IntermediateField ℚ ℝ,Module.finrank ℚ F=3 ∧ ∃ b : Basis (Fin 3) ℚ F,
      (∀ i,(b i:ℝ)=d i) ∧
      Function.Bijective (fun z : F => fun i => Algebra.trace ℚ F (z*b i)) ∧
      ∀ z : F,H g (fun i => Algebra.trace ℚ F (z*b i))=
        H g (fun i => Algebra.trace ℚ F (b i))*Algebra.norm ℚ z := by
  obtain ⟨F,hF,hspan⟩ := TernaryCriticalField.recover g d h₀ indep singular radical
  letI : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by rw [hF]; decide)
  letI : NumberField F := {}
  let L := TernaryCriticalField.observation d
  let l : Weights →ₗ[ℚ] F := L.codRestrict F.toSubalgebra.toSubmodule (fun w => (hspan _).2 ⟨w,rfl⟩)
  have hi : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr indep)
  have hin : Function.Injective l := fun x y hh => hi (congrArg Subtype.val hh)
  have sur : Function.Surjective l := by
    intro z; obtain ⟨w,hw⟩ := (hspan (z:ℝ)).1 z.property
    exact ⟨w,Subtype.ext hw⟩
  let e := LinearEquiv.ofBijective l ⟨hin,sur⟩
  let b := (Pi.basisFun ℚ (Fin 3)).map e
  have hb (i : Fin 3) : ((b i:F):ℝ)=d i := by
    change linearR ((Pi.basisFun ℚ (Fin 3)) i) d=d i
    simp only [linearR,Pi.basisFun_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  have hJ (j : Fin 3) : J g (b : Fin 3 → F) (axis j)=0 := by
    apply (algebraMap F ℝ).injective
    rw [mapJ,map_zero]
    have hv : (fun i => algebraMap F ℝ (axis (R:=F) j i))=ratVec (axis (R:=ℚ) j) := by
      funext i; by_cases hi : i=j <;> simp [axis,hi,ratVec]
    have hd : (fun i => algebraMap F ℝ (b i))=d := funext hb
    rw [hd,hv,J_real,singular]
  refine ⟨F,hF,b,hb,trace_bijective b hF,?_⟩
  intro z
  have hh := trace_norm g (b : Fin 3 → F) hF hJ z
  change H g (fun i => Algebra.trace ℚ F (z*b i))=
    H g (fun i => Algebra.trace ℚ F ((1:F)*b i))*Algebra.norm ℚ z at hh
  simpa only [one_mul] using hh

end TernaryConjugateAxes
