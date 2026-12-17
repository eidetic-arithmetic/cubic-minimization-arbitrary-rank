import CubicTernaryPacketModel
namespace CubicDerivedTernaryChart
open NumberField CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicOrderBalance CubicPrincipalStates
open CubicPolyhedra CubicIntegerJets CubicEssentialContact CubicDeformedBox CubicCriticalQuartic CubicPenaltyLimit
open CubicGeometricJets CubicSurfaceField CubicCompactInequality CubicIntegralChart CubicTernaryResidualPresentation
open CubicTernaryAffineNorm CubicTernaryPacketFields CubicTernaryPowerSignature CubicTernaryTraceMatrix CubicStrictCellFaces
open CubicPowerNormTransport CubicTernaryPacketModel TernarySlices CubicOrientedPowerChart CubicShiftedJets
open scoped Matrix NumberField

def embeddingBits (S : ℕ) := 4*orderBits S+1
def entryBits (S : ℕ) := 3*embeddingBits S+2
def parameterBits (S : ℕ) := 4*entryBits S+S+affineBits S (shiftBits S)+shiftBits S+10
def width (S : ℕ) := CubicTernaryPacketFields.width (parameterBits S)

theorem budget (S : ℕ) : entryBits S≤parameterBits S ∧ shiftBits S≤parameterBits S ∧
    3*entryBits S+S≤parameterBits S ∧ affineBits S (shiftBits S)≤parameterBits S := by
  unfold parameterBits; omega

theorem derived (g : Input 3) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S) (core : Core g S) :
    Nonempty (Model g (width S)) := by
  classical
  obtain ⟨d,⟨box,j,top⟩,hc,hg,hq⟩ := core.1.2.2.2.2.2.2
  have co := core.1.2.2.2.2.1
  have hd : d∈locus (test g j) := ⟨box,(CubicCriticalQuartic.zero g j d (co d box.1)).mpr ⟨hc,hg,hq,top⟩⟩
  obtain ⟨nf,b,κ,deg,hb,kn,⟨τ,nt⟩,_,factor,E,en,_,integ,all⟩ := CubicTernaryTracePresentation.norm g S m core j d hd
  let F := coordField d
  letI := nf
  let σ : F →+* ℝ := algebraMap F ℝ
  let u (i : Fin 3) : 𝓞 F := ⟨(E:F)*b i,integ i⟩
  have pos := CubicCriticalSupport.ternary g S _ m ((CubicCriticalSupport.twelve S).trans
    (Nat.mul_le_mul_right _ (by decide : 12≤CubicShortConeDirection.multiplier))) core.1 d ⟨box,j,top⟩ hc hg hq
  obtain ⟨p,i,pdeg,gen,gi,gb⟩ := CubicTernaryOrderGenerator.generator b deg E en integ (embeddingBits S) all
  let t := u i
  have ht : (t:F)=p.gen := gen.symm
  let M := matrix u t
  have det : M.det≠0 := nonsingular p pdeg b E en u (fun _ => rfl) t ht
  have size := entries deg u t (embeddingBits S) all (fun φ => all φ i)
  obtain ⟨a,B,c,sig⟩ := signature p pdeg gi σ τ nt
  have realB : |σ p.gen|≤(2:ℝ)^embeddingBits S := by simpa [CubicEmbeddingPresentation.realComplex] using gb (CubicEmbeddingPresentation.realComplex σ)
  have emb := CubicTernaryPowerSignature.sizes sig (embeddingBits S) realB
    ((Complex.abs_re_le_norm _).trans (gb τ)) (by simpa using (Complex.abs_im_le_norm _).trans (gb τ))
  let k := leadZ g (M.mulVec (axisZ 0))
  obtain ⟨ke,conversion⟩ := transport g p b E u (fun _ => rfl) t ht κ factor
  have nz : k≠0 := by
    intro z; have e : (k:ℚ)≠0 := ke ▸ mul_ne_zero (pow_ne_zero _ (by exact_mod_cast en)) kn
    exact e (by rw [z,Int.cast_zero])
  have ksize : small k (3*entryBits S+S) := by
    have lim (l : Fin 3) : |M.mulVec (axisZ 0) l|≤(2:ℤ)^entryBits S := by
      simpa [Matrix.mulVec,dotProduct,axisZ,mul_ite] using size l 0
    have h := (CubicConcaveDirection.eval_bound (part 3 g) _ _ lim).trans
      (mul_le_mul_of_nonneg_left ((mass_part 3 g).trans m) (by positivity))
    rw [←pow_add] at h; exact h
  have norm (x : Vec) : M.det^3*leadZ g x=k*(orderNorm a B c).val (M.adjugate.mulVec x) := by
    have e := conversion x; rw [order p pdeg σ τ nt sig] at e; exact_mod_cast e
  obtain ⟨w,wfit⟩ := CubicTernaryShortTranslation.exists_shift g S m core j d hd
  obtain ⟨D,s,dp,ds,ss,jets⟩ := CubicTernaryShortTranslation.short g S m core.2.1 w wfit
  let h := CubicTernaryAffineNorm.residual g D s 0
  let r (l) := CubicTernaryAffineNorm.residual g D s (axisZ l)-h
  have drift (x : Vec) : D^3*evalZ g x=leadZ g (arg D s x)+(h+CubicShortKernel.pair r x) := by
    have e := affine g D s dp jets x
    change D^3*evalZ g x-leadZ g (arg D s x)=h+_ at e
    exact sub_eq_iff_eq_add'.mp e
  have bounds := CubicTernaryAffineNorm.sizes g D s S (shiftBits S) m ((abs_of_pos dp).trans_le ds) ss
  let y := τ p.gen
  let θ := σ p.gen
  let l := direction M k*D
  have haxis : ((M.map (Int.castRingHom ℝ)).mulVec (CubicNormPolyhedron.axis y.re |y.im|))=
      (((θ-y.re)^2+y.im^2)*(E:ℝ)) • d := by
    have ax := CubicPowerAxis.real_axis σ τ deg nt u t
    change (M.map (Int.castRingHom ℝ)).mulVec (CubicNormPolyhedron.axis (τ (t:F)).re |(τ (t:F)).im|)=_ at ax
    rw [ht] at ax
    rw [ax]; funext j; change _*σ ((E:F)*b j)=_*d j
    rw [map_mul,map_intCast,show σ (b j)=d j from hb j]; ring
  have axis := CubicPowerAxis.backward_axis M det l (mul_ne_zero (orient_spec _).2.2 dp.ne') y.re |y.im|
  rw [haxis,smul_smul] at axis
  have cop (l) : 0≤leadZ g (axisZ l) := by
    have h := co (CubicQuadraticThreshold.real (axisZ l)) (fun j => by by_cases e : j=l <;> simp [CubicQuadraticThreshold.real,axisZ,e])
    rw [CubicIntegerDifference.eval_int] at h; exact_mod_cast h
  obtain ⟨ec,uc,kc,ac⟩ := budget S
  exact assemble g M D k h a B c s r θ y.re |y.im| sig det dp nz cop norm drift d pos _ axis (parameterBits S)
    (fun i j => CubicTernaryPacketFields.mono (size i j) ec) (CubicTernaryPacketFields.mono ((abs_of_pos dp).trans_le ds) uc)
    (CubicTernaryPacketFields.mono ksize kc) (fun i => CubicTernaryPacketFields.mono (ss i) uc)
    (CubicTernaryPacketFields.mono bounds.1 ac) (fun i => CubicTernaryPacketFields.mono (bounds.2 i) ac)
    (CubicTernaryPacketFields.mono emb.1 ec) (CubicTernaryPacketFields.mono emb.2.1 ec) (CubicTernaryPacketFields.mono emb.2.2 ec)
end CubicDerivedTernaryChart
