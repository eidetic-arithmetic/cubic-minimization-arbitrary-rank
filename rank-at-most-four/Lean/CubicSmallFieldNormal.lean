import CubicTraceRelations
namespace CubicSmallFieldNormal
open CubicPolyhedra CubicSurfaceField CubicSurfaceClassification CubicRationalEnvelope CubicSingularJoins
open CubicIntegralCoordinates CubicTraceRelations NumberField
open scoped BigOperators NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem relation (x : Fin 4 → K) (deg : Module.finrank ℚ K=3) :
    ∃ a : Point 4,a≠0 ∧ ∑ j,(a j:K)*x j=0 := by
  have dep : ¬LinearIndependent ℚ x := fun i => by have cap := i.fintype_card_le_finrank; rw [deg,Fintype.card_fin] at cap; omega
  rw [Fintype.linearIndependent_iff] at dep; push_neg at dep
  obtain ⟨q,zero,k,nz⟩ := dep
  let a := OneRecessionDirection.integral q
  let D := OneRecessionDirection.denominator q
  have eq (i) : (a i:K)=(D:K)*(q i:K) := by
    have h : (a i:ℚ)=(D:ℚ)*q i := by simpa [a,D,mul_comm] using OneRecessionDirection.integral_eq q i
    exact_mod_cast congrArg (algebraMap ℚ K) h
  refine ⟨a,fun e => OneRecessionDirection.integral_ne nz (congrFun e k),?_⟩
  simp only [eq,mul_assoc,←Finset.mul_sum]
  rw [show ∑ i,(q i:K)*x i=0 by simpa [Algebra.smul_def] using zero,mul_zero]

def width (B : ℕ) := 72*(2*(5*B+1)+3)

theorem small (x : Fin 4 → K) (ι : K →+* ℝ) (B : ℕ) (deg : Module.finrank ℚ K=3)
    (ind : LinearIndependent ℂ (fun φ : K →+* ℂ => φ ∘ x))
    (roots : ∀ i,∃ F : Polynomial ℤ,F≠0 ∧ (∀ j,|F.coeff j|≤(2:ℤ)^B) ∧
      (F.map (Int.castRingHom ℝ)).IsRoot (ι (x i))) :
    ∃ a : Point 4,a≠0 ∧ (∑ i,(a i:K)*x i=0) ∧ ∀ i,|a i|≤(2:ℤ)^width B := by
  classical
  obtain ⟨D,nz,_,integ,norm⟩ := common x ι B roots
  let y (i : Fin 4) : 𝓞 K := ⟨(D:K)*x i,integ i⟩
  have si : LinearIndependent ℂ (fun φ : K →+* ℂ => φ ∘ fun i => (y i:K)) := by
    rw [Fintype.linearIndependent_iff] at ind ⊢
    intro c h φ
    apply ind c _ φ
    ext i
    have hi := congrFun h i
    change (∑ e : K →+* ℂ,c e • (e ∘ fun l => (y l:K))) i=0 at hi
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,y,map_mul,map_intCast] at hi ⊢
    have hsum : (D:ℂ)*(∑ e,c e*e (x i))=0 := by
      rw [Finset.mul_sum]
      convert hi using 1
      apply Finset.sum_congr rfl; intro e _; change _=c e*e ((D:K)*x i); rw [map_mul,map_intCast]; ring
    exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast nz)
  let E := 5*B+1
  have h (φ : K →+* ℂ) (i) : ‖φ (y i:K)‖≤(2:ℝ)^E := by simpa [y,E,mul_comm] using norm φ i
  have b (i j) : |gram y i j|≤(2:ℤ)^(2*E+2) := by
    have e := entries y 3 E deg h i j
    rw [pow_add]; norm_num at e ⊢; linarith only [e,show 0≤(2:ℤ)^(2*E) by positivity]
  obtain ⟨w,wn,wz⟩ := relation (fun i => (y i:K)) deg
  obtain ⟨a,an,zero,cap⟩ := CubicShortKernel.bounded (gram y) (2*E+2) b ⟨w,wn,(kernel y si w).mpr wz⟩
  have eq := (kernel y si a).mp zero
  have scale : ∑ i,(a i:K)*(y i:K)=(D:K)*(∑ i,(a i:K)*x i) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; change _*((D:K)*_)=_; ring
  rw [scale] at eq
  refine ⟨a,an,(mul_eq_zero.mp eq).resolve_left (by exact_mod_cast nz),fun i => ?_⟩
  simpa [CubicShortKernel.four_five.1,E,width] using cap i

theorem envelope (x : Vec 4 ℝ) [NumberField (coordField x)] (B : ℕ) (deg : Module.finrank ℚ (coordField x)=3)
    (ind : LinearIndependent ℂ (fun φ : coordField x →+* ℂ => φ ∘ coord x))
    (roots : ∀ i,∃ F : Polynomial ℤ,F≠0 ∧ (∀ j,|F.coeff j|≤(2:ℤ)^B) ∧
      (F.map (Int.castRingHom ℝ)).IsRoot (x i)) :
    ∃ a : Point 4,a≠0 ∧ conjugateSpan x=LinearMap.ker (equation (K:=ℂ) a) ∧ ∀ i,|a i|≤(2:ℤ)^width B := by
  obtain ⟨a,ne,z,sz⟩ := small (coord x) (algebraMap (coordField x) ℝ) B deg ind roots
  have incl : conjugateSpan x≤LinearMap.ker (equation (K:=ℂ) a) := by
    apply Submodule.span_le.mpr; rintro _ ⟨φ,rfl⟩
    change ∑ i,(a i:ℂ)*φ (coord x i)=0
    simpa using congrArg φ z
  have proper : LinearMap.ker (equation (K:=ℂ) a)≠⊤ := by
    intro e; apply ne; funext i
    have h : (Pi.basisFun ℂ (Fin 4)) i∈LinearMap.ker (equation (K:=ℂ) a) := e ▸ Submodule.mem_top
    change ∑ l,(a l:ℂ)*(Pi.basisFun ℂ (Fin 4) i l)=0 at h
    have z : (a i:ℂ)=0 := by simpa [Pi.basisFun_apply,Pi.single_apply,mul_ite] using h
    exact_mod_cast z
  have dim := (integral_envelope x deg ind).1
  have cap := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  simp only [finrank_top,Module.finrank_fin_fun] at cap
  exact ⟨a,ne,Submodule.eq_of_le_of_finrank_le incl (by rw [dim]; exact Nat.le_of_lt_succ cap),sz⟩

end CubicSmallFieldNormal
