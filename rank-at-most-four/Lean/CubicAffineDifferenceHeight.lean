import CubicIntegerDifference
import CubicConcaveDirection
namespace CubicAffineDifferenceHeight
open CubicPolyhedra RationalProjection CubicRadicalKernel CubicIntegerJets CubicIntegerDifference CubicDifferences
open TernarySlices
variable {n : ℕ}

def constant (f : Input n) (v : Point n) := evalZ (diff f v) 0
def normal (f : Input n) (v : Point n) (i : Fin n) := evalZ (diff f v) (axisZ i)-constant f v
def pair (a x : Point n) := CubicShortKernel.pair a x

theorem pair_cast (a x : Point n) : (pair a x:ℚ)=dot (rational a) (rational x) := by
  simp [pair,CubicShortKernel.pair,dot,rational]

theorem affine (f : Input n) (v : Point n) (ker : InKernel (objective f) (rational v)) (x : Point n) :
    evalZ (diff f v) x=constant f v+pair (normal f v) x := by
  let p := affineData (objective f) v
  have e (y : Point n) : (evalZ (diff f v) y:ℚ)=p.b+dot p.a (rational y) := by
    rw [correct_eval,represents]; exact affine_of_kernel _ _ ker _
  have b : (constant f v:ℚ)=p.b := by simpa [constant,rational,dot] using e 0
  have a : rational (normal f v)=p.a := by
    funext i; change ((evalZ (diff f v) (axisZ i)-constant f v:ℤ):ℚ)=_
    rw [Int.cast_sub,e,dot_axis,b]; ring
  have eq : (evalZ (diff f v) x:ℚ)=(constant f v:ℚ)+(pair (normal f v) x:ℚ) := by rw [pair_cast,a,b,e]
  exact_mod_cast eq

theorem rational_affine (f : Input n) (v : Point n) (ker : InKernel (objective f) (rational v)) (x : Point n) :
    evaluate (delta (objective f) v) x=(constant f v:ℚ)+dot (rational (normal f v)) (rational x) := by
  rw [←represents,←correct_eval,affine f v ker,Int.cast_add,pair_cast]

def bits (S R : ℕ) := 3*R+3+S

theorem sizes (f : Input n) (v : Point n) (S R : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (size : ∀ i,|v i|≤(2:ℤ)^R) : |constant f v|≤(2:ℤ)^bits S R ∧ ∀ i,|normal f v i|≤(2:ℤ)^(bits S R+1) := by
  have H := (CubicIntegerDifference.mass f v R size).trans (mul_le_mul_of_nonneg_left m (by positivity))
  rw [←pow_add] at H
  have e (y : Point n) (one : ∀ i,|y i|≤1) : |evalZ (diff f v) y|≤(2:ℤ)^bits S R := by
    have h := CubicConcaveDirection.eval_bound (diff f v) y 0 (by simpa using one)
    simpa using h.trans (by simpa using H)
  have b := e 0 (by simp)
  refine ⟨b,fun i => ?_⟩
  have a := e (axisZ i) (fun j => by by_cases h : j=i <;> simp [axisZ,h])
  unfold normal; apply (abs_sub ..).trans ((add_le_add a b).trans_eq ?_)
  rw [pow_succ]; ring

theorem pair_bound (r : n≤4) (a v : Point n) (A R : ℕ) (ab : ∀ i,|a i|≤(2:ℤ)^A)
    (vb : ∀ i,|v i|≤(2:ℤ)^R) : |pair a v|≤(2:ℤ)^(A+R+2) := by
  calc |pair a v| ≤ ∑ i, |a i*v i| := by unfold pair CubicShortKernel.pair; exact Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _i : Fin n, (2:ℤ)^(A+R) := Finset.sum_le_sum fun i _ => by
         rw [abs_mul,pow_add]; exact mul_le_mul (ab i) (vb i) (abs_nonneg _) (by positivity)
       _ = (n:ℤ)*2^(A+R) := by simp
       _ ≤ 4*2^(A+R) := mul_le_mul_of_nonneg_right (by exact_mod_cast r) (by positivity)
       _ = _ := by rw [pow_add]; ring
end CubicAffineDifferenceHeight
