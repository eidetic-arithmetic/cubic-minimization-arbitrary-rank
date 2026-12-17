import CubicContactRowGap
import CubicPrescribedFacetSlice
namespace CubicScalarSlopeLevel
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality
open CubicShiftedJets CubicEssentialContact CubicContactRowGap CubicPenaltyLimit CubicCriticalQuartic
open CubicScalarJetHeight CubicScalarDifference TernarySlices RationalProjection CubicQuadraticThreshold

def row (g : Input 4) (s : Point 4) : Point 4 := fun i => back g s (axisZ i)-back g s 0
def exponent (S T : ℕ) := bits S T+S+2

theorem off (g : Input 4) (k : Fin 4) (s : Point 4) (a : ℚ) (p : TernaryQuadratic.Aff 4)
    (data : DifferenceData (objective g) k s a p) (i : Fin 4) (ne : i≠k) : (row g s i:ℚ)= -p.a i := by
  have eq (x : Point 4) : (back g s x:ℚ)=a*((x k:ℚ)^3-((x k:ℚ)-(s k:ℚ))^3)-p.val x := by
    change ((evalZ g x-evalZ g (x-s):ℤ):ℚ)=_; rw [Int.cast_sub,correct_eval,correct_eval]; exact data.2.2 x
  simp only [row,Int.cast_sub,eq,TernaryQuadratic.Aff.val,CubicRadicalKernel.dot_axis]
  simp [axisZ,Ne.symm ne,dot,rational]

theorem sign (g : Input 4) (k : Fin 4) (s : Point 4) (a : ℚ) (p : TernaryQuadratic.Aff 4)
    (data : DifferenceData (objective g) k s a p) (d : V 4) (dz : d k=0) :
    val (row g s) d= -(∑ i,(p.a i:ℝ)*d i) := by
  unfold val; rw [←Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _
  by_cases eq : i=k
  · simp [eq,dz]
  · have e : (row g s i:ℝ)= -(p.a i:ℝ) := by exact_mod_cast off g k s a p data i eq
    rw [e,neg_mul]

theorem falling (g : Input 4) (S R : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S) (core : Core g S)
    (j : Fin 4) (d : V 4) (hd : d∈locus (test g j)) (k : Fin 4) (s : Point 4) (a : ℚ)
    (p : TernaryQuadratic.Aff 4) (data : DifferenceData (objective g) k s a p)
    (sb : ∀ i,|s i|≤(2:ℤ)^R) (dz : d k=0) (pos : ∀ i,i≠k → 0<d i)
    (down : val (row g s) d<0) : ∃ y : Point 4, Hit g y ∧ y k≤(2:ℤ)^(exponent S (fieldBits S R)+R) := by
  let T := fieldBits S R
  let G := bits S T
  let J := 2^exponent S T
  let u := ∑ i,(p.a i:ℝ)*d i
  have bs := (sizes g s k S R m sb).2.1
  have gap := CubicContactRowGap.gap g S T m core j d hd (row g s) bs down.ne
  rw [abs_of_neg down,sign g k s a p data d dz,neg_neg] at gap
  have posG : 0<(2:ℝ)^G := by positivity
  have prod : 1<u*(2:ℝ)^G := (div_lt_iff₀ posG).mp gap
  have size : (CubicPolarChart.mass g:ℝ)≤(2:ℝ)^S := by exact_mod_cast m
  have je : (J:ℝ)=(2:ℝ)^G*2^S*4 := by simp [J,exponent,G,pow_add]
  have drift : 3*(CubicPolarChart.mass g:ℝ)<(J:ℝ)*u := by
    rw [je]; have e := mul_lt_mul_of_pos_right prod (pow_pos (by norm_num : (0:ℝ)<2) S)
    nlinarith only [size,e,pow_pos (by norm_num : (0:ℝ)<2) S]
  have cop := core.1.2.2.2.2.1
  obtain ⟨z,_,q,_⟩ := (CubicCriticalQuartic.zero _ _ _ (cop d hd.1.1)).mp hd.2
  obtain ⟨y,nn,eq,low⟩ := CubicPrescribedFacetSlice.fixed g d hd.1 cop z q k s a p data dz pos J drift 1
  refine ⟨y,⟨nn,by rw [CubicIntegerDifference.eval_int]; exact_mod_cast (by omega : evalZ g y≤0)⟩,?_⟩
  rw [eq,pow_add]; change (↑(2^exponent S T:ℕ):ℤ)*s k≤_
  push_cast; exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (sb k)) (by positivity)
end CubicScalarSlopeLevel
