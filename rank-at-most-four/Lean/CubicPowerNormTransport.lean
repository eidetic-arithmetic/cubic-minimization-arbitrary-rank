import CubicTernaryTraceMatrix

namespace CubicPowerNormTransport
open NumberField CubicNormCertificates CubicPrincipalStates CubicDenseCertificates CubicOrderBalance
open CubicMinkowskiBalance CubicCertificateLattice CubicEmbeddingPresentation
open CubicPolyhedra TernaryConjugateAxes CubicTernaryPowerSignature CubicTernaryTraceMatrix
open CubicIntegerJets CubicTernaryAffineNorm TernarySlices
open scoped NumberField Matrix
variable {K : Type*} [Field K] [NumberField K]

theorem real_element (p : PowerBasis ℚ K) (σ : K →+* ℝ) (z : Vec) :
    σ (element p z)=realValue (σ p.gen) z := by simp [element,Algebra.smul_def,Fin.sum_univ_three,realValue,mul_comm]

theorem order (p : PowerBasis ℚ K) (dim : p.dim=3) (σ : K →+* ℝ) (τ : K →+* ℂ)
    (non : ¬ComplexEmbedding.IsReal τ) {a b c : ℤ}
    (sig : Signature a b c (σ p.gen) (τ p.gen).re |(τ p.gen).im|) (z : Vec) :
    Algebra.norm ℚ (element p z)=((orderNorm a b c).val z:ℚ) := by
  apply (Rat.castHom ℝ).injective
  change (Algebra.norm ℚ (element p z):ℝ)=(((((orderNorm a b c).val z):ℤ):ℚ):ℝ)
  rw [field_norm σ τ (p.finrank.trans dim) non,real_element,Rat.cast_intCast,norm_formula sig,CubicOrderBalance.coordinate]
  congr 1
  let t := τ p.gen
  have ev : τ (element p z)=(z 0:ℂ)+t*(z 1:ℂ)+t^2*(z 2:ℂ) := by
    simp [element,Algebra.smul_def,Fin.sum_univ_three,t,mul_comm]
  rw [ev,Complex.normSq_apply]; change _=(_+_+_ :ℝ)^2+(_+_ :ℝ)^2
  simp only [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,Complex.intCast_re,
    Complex.intCast_im,sq t,mul_zero,sub_zero,zero_add,add_zero]
  change _=((z 0:ℝ)+t.re*(z 1:ℝ)+(t.re^2-|t.im|^2)*_)^2+(|t.im| *_+(2*t.re*|t.im|)*_)^2
  rcases abs_cases t.im with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> dsimp only [t] at * <;> ring

theorem homogeneous (g : Objective 3) (d : ℚ) (x : Fin 3 → ℚ) :
    H g (d • x)=d^3*H g x := by
  induction g with
  | nil => simp [H]
  | cons t g ih =>
    obtain ⟨q,t⟩ := t
    change _*TernaryConjugateAxes.mon _ t+H g _=d^3*(_*TernaryConjugateAxes.mon _ t+H g _)
    rw [ih]; cases t <;> simp [TernaryConjugateAxes.mon] <;> ring

theorem trace_integer (p : PowerBasis ℚ K) (b : Basis (Fin 3) ℚ K) (E : ℤ)
    (u : Fin 3 → 𝓞 K) (hu : ∀ i,(u i:K)=(E:K)*b i) (t : 𝓞 K) (ht : (t:K)=p.gen) (z : Vec) :
    rational ((matrix u t).mulVec z)=(E:ℚ) • traceCoordinates (b : Fin 3 → K) (element p z) := by
  have eq := coordinates p b E u hu t ht (rational z)
  exact (funext ((Int.castRingHom ℚ).map_mulVec (matrix u t) z)).trans eq

theorem transport (g : Input 3) (p : PowerBasis ℚ K) (b : Basis (Fin 3) ℚ K) (E : ℤ)
    (u : Fin 3 → 𝓞 K) (hu : ∀ i,(u i:K)=(E:K)*b i) (t : 𝓞 K) (ht : (t:K)=p.gen) (κ : ℚ)
    (factor : ∀ z : K,H (objective g) (traceCoordinates (b : Fin 3 → K) z)=κ*Algebra.norm ℚ z) :
    let M := matrix u t
    let k := leadZ g (M.mulVec (axisZ 0))
    (k:ℚ)=(E:ℚ)^3*κ ∧ ∀ x : Vec,
      (M.det:ℚ)^3*(leadZ g x:ℚ)=(k:ℚ)*Algebra.norm ℚ (element p (M.adjugate.mulVec x)) := by
  let M := matrix u t
  have val (z : Vec) : (leadZ g (M.mulVec z):ℚ)=(E:ℚ)^3*κ*Algebra.norm ℚ (element p z) := by
    rw [lead_eq,trace_integer p b E u hu t ht,homogeneous,factor,mul_assoc]
  have one : element p (axisZ 0)=1 := by simp [element,axisZ,Fin.sum_univ_three]
  have mult := val (axisZ 0); rw [one,map_one,mul_one] at mult
  refine ⟨mult,fun x => ?_⟩
  have v := val (M.adjugate.mulVec x)
  rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,lead_eq] at v
  have e : rational (M.det • x)=(M.det:ℚ) • rational x := by funext i; simp [rational]
  rw [e,homogeneous,←lead_eq] at v
  rw [mult]; exact v
end CubicPowerNormTransport
