import CubicTernaryShortTranslation
namespace CubicTernaryAffineNorm
open CubicPolyhedra CubicIntegerJets CubicEssentialContact CubicFieldQuadraticJet TernaryNormTranslation
open TernaryAffineDescent CubicShiftedJets TernaryConjugateAxes RationalProjection
open CubicDeformedBox CubicPenaltyLimit CubicCriticalQuartic CubicIntegralChart CubicCompactInequality
open CubicSurfaceField CubicCriticalTail CubicGeometricJets
open CubicQuadraticThreshold
open scoped Polynomial
def leadZ (g : Input 3) (x : Point 3) := evalZ (part 3 g) x

theorem lead_eq (g : Input 3) (x : Point 3) : (leadZ g x:ℚ)=H (objective g) (rational x) := by
  apply (algebraMap ℚ ℝ).injective
  rw [mapH,H_real,←CubicGeometricJets.leading]
  change ((leadZ g x:ℚ):ℝ)=_
  push_cast
  convert (CubicIntegerDifference.eval_int (part 3 g) x).symm using 2

def arg (D : ℤ) (s x : Point 3) : Point 3 := fun i => D*x i+s i
def residual (g : Input 3) (D : ℤ) (s x : Point 3) := D^3*evalZ g x-leadZ g (arg D s x)

theorem affine (g : Input 3) (D : ℤ) (s : Point 3) (dp : 0<D)
    (shift : jet (objective g) (rational s)=(D:ℚ) • quadraticCoefficients (objective g)) :
    ∀ x : Point 3,residual g D s x=residual g D s 0+CubicShortKernel.pair
      (fun i => residual g D s (TernarySlices.axisZ i)-residual g D s 0) x := by
  let f := objective g
  let w := (D:ℚ)⁻¹ • rational s
  have dn : (D:ℚ)≠0 := by exact_mod_cast dp.ne'
  have j : jet f w=quadraticCoefficients f := by rw [show jet f w=(D:ℚ)⁻¹ • jet f (rational s) from map_smul ..,shift,inv_smul_smul₀ dn]
  have tr := translation f w
  have quad (x : V 3) : TernarySecondOrder.quad f x=TernarySecondOrder.quad (translate f w) x := by
    rw [tr.2.1,←jet_value,j,quadratic_value]
  obtain ⟨p,b,rest⟩ := affine_remainder f _ (fun x => (tr.1 x).symm) quad
  have pol (x : Point 3) : ((leadZ g (arg D s x):ℤ):ℝ)=(D:ℝ)^3*(evaluate (translate f w) x:ℝ) := by
    rw [tr.2.2,←TernaryLeading.form_scale]
    have eq : real (arg D s x)=(fun i => (D:ℝ)*(TernaryRationalZero.castPoint x+CubicFieldQuadraticJet.ratVec w) i) := by
      funext i; change ((D*x i+s i:ℤ):ℝ)=(D:ℝ)*((x i:ℝ)+(((D:ℚ)⁻¹*(s i:ℚ):ℚ):ℝ))
      push_cast; field_simp [show (D:ℝ)≠0 by exact_mod_cast dp.ne']; ring
    rw [←eq,←CubicGeometricJets.leading,CubicIntegerDifference.eval_int]; rfl
  have F (x : Point 3) : (residual g D s x:ℚ)=(D:ℚ)^3*(b+dot p (rational x)) := by
    have E := rest x; rw [perturb_value] at E
    have P : (leadZ g (arg D s x):ℚ)=(D:ℚ)^3*evaluate (translate f w) x := by exact_mod_cast pol x
    unfold residual; push_cast; rw [P,correct_eval]; change (D:ℚ)^3*evaluate f x-_=_
    rw [E]; ring
  let c := residual g D s 0
  let a (i) := residual g D s (TernarySlices.axisZ i)-c
  have cb : (c:ℚ)=(D:ℚ)^3*b := by simpa [c,rational,dot] using F 0
  have ab (i) : (a i:ℚ)=(D:ℚ)^3*p i := by
    change ((residual g D s (TernarySlices.axisZ i)-c:ℤ):ℚ)=_
    rw [Int.cast_sub,F,CubicRadicalKernel.dot_axis,cb]; ring
  intro x; change residual g D s x=c+CubicShortKernel.pair a x
  apply (Int.cast_injective (α:=ℚ)); rw [Int.cast_add,F,cb,mul_add]; congr 1
  simp [CubicShortKernel.pair,ab,dot,rational,Finset.mul_sum,mul_assoc]

def affineBits (S U : ℕ) := 3*(U+1)+S+2

theorem sizes (g : Input 3) (D : ℤ) (s : Point 3) (S U : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S)
    (Dsize : |D|≤(2:ℤ)^U) (ss : ∀ i,|s i|≤(2:ℤ)^U) :
    |residual g D s 0|≤(2:ℤ)^affineBits S U ∧
    ∀ i,|residual g D s (TernarySlices.axisZ i)-residual g D s 0|≤(2:ℤ)^affineBits S U := by
  let H : ℤ := 2^U
  let T := 3*(U+1)+S
  have cap (x : Point 3) (small : ∀ i,|x i|≤1) : |residual g D s x|≤(2:ℤ)^(T+1) := by
    have e0 := CubicConcaveDirection.eval_bound g x 0 (by simpa using small)
    have e : |evalZ g x|≤(2:ℤ)^S := (by simpa using e0 : |evalZ g x|≤CubicPolarChart.mass g).trans m
    have scale := mul_le_mul (pow_le_pow_left₀ (abs_nonneg D) Dsize 3) e (abs_nonneg _) (by positivity)
    have a : |D^3*evalZ g x|≤(2:ℤ)^T := by
      rw [abs_mul,abs_pow]; apply scale.trans
      rw [←pow_mul,←pow_add]; apply pow_le_pow_right₀ (by decide); dsimp only [T]; omega
    have range (i) : |arg D s x i|≤(2:ℤ)^(U+1) := by
      apply (abs_add_le ..).trans; rw [abs_mul,pow_succ]; have p := mul_le_mul Dsize (small i) (abs_nonneg _) (by positivity)
      linarith only [p,ss i]
    have lead := (CubicConcaveDirection.eval_bound (part 3 g) _ (U+1) range).trans
      (mul_le_mul_of_nonneg_left ((mass_part 3 g).trans m) (by positivity))
    rw [←pow_add] at lead
    unfold residual; apply (abs_sub ..).trans ((add_le_add a lead).trans_eq ?_); rw [pow_succ]; ring
  have c := cap 0 (by simp)
  refine ⟨c.trans (pow_le_pow_right₀ (by decide) (by unfold affineBits; dsimp only [T]; omega)),fun i => ?_⟩
  have h := cap (TernarySlices.axisZ i) (fun j => by by_cases eq : j=i <;> simp [TernarySlices.axisZ,eq])
  apply (abs_sub ..).trans ((add_le_add h c).trans_eq ?_)
  change (2:ℤ)^(T+1)+2^(T+1)=2^((T+1)+1); rw [pow_succ _ (T+1)]; ring
end CubicTernaryAffineNorm
