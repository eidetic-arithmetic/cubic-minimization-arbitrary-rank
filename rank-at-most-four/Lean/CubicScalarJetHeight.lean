import CubicAffineDifferenceHeight
import CubicScalarDifference
namespace CubicScalarJetHeight
open CubicPolyhedra CubicIntegerJets CubicIntegerDifference TernarySlices CubicScalarDifference RationalProjection
variable {n : ℕ}

def back (g : Input n) (s x : Point n) := evalZ g x-evalZ g (x-s)

theorem at_zero (g : Input n) (s x : Point n) : back g s x= -evalZ (diff g (-s)) x := by
  rw [difference]; dsimp [back,sub_eq_add_neg]; ring

/-- Doubling the backward difference makes its quadratic normal coefficient
integral. The remaining first differences recover every mixed affine coefficient. -/
theorem interpolate (g : Input 4) (k : Fin 4) (s : Point 4) (a : ℚ) (p : TernaryQuadratic.Aff 4)
    (data : DifferenceData (objective g) k s a p) :
    let F := back g s
    let c := F 0
    let b (i : Fin 4) := F (axisZ i)-c
    let A := F (axisZ k+axisZ k)-2*F (axisZ k)+c
    0<A ∧ ∀ x : Point 4,2*F x=A*((x k)^2-x k)+2*(c+CubicShortKernel.pair b x) := by
  let F := back g s
  let c := F 0
  let b (i : Fin 4) := F (axisZ i)-c
  let A := F (axisZ k+axisZ k)-2*F (axisZ k)+c
  let q : ℚ := 3*a*(s k:ℚ)
  let t : ℚ := -3*a*(s k:ℚ)^2
  let u : ℚ := a*(s k:ℚ)^3-p.b
  let row (i : Fin 4) : ℚ := (if i=k then t else 0)-p.a i
  have dotR (x : Point 4) : dot row (rational x)=t*(x k:ℚ)-dot p.a (rational x) := by
    simp [dot,row,sub_mul,Finset.sum_sub_distrib,ite_mul,rational]
  have rep (x : Point 4) : (F x:ℚ)=q*(x k:ℚ)^2+dot row (rational x)+u := by
    have h := data.2.2 x; rw [←correct_eval,←correct_eval,TernaryQuadratic.Aff.val] at h
    change ((evalZ g x-evalZ g (x-s):ℤ):ℚ)=_
    rw [Int.cast_sub,h,dotR]; dsimp only [q,t,u]; ring
  have cEq : (c:ℚ)=u := by simpa [rational,dot] using rep 0
  have entry (i) : (b i:ℚ)=q*(if k=i then 1 else 0)+row i := by
    change ((F (axisZ i)-c:ℤ):ℚ)=_
    rw [Int.cast_sub,rep,CubicRadicalKernel.dot_axis,cEq]; by_cases h : k=i <;> simp [axisZ,h] <;> ring
  have qEq : (A:ℚ)=2*q := by
    change ((F (axisZ k+axisZ k)-2*F (axisZ k)+c:ℤ):ℚ)=_
    push_cast; rw [rep,rep,cEq,CubicRadicalKernel.dot_add_vec,CubicRadicalKernel.dot_axis]; simp [axisZ]; ring
  have lin (x : Point 4) : (CubicShortKernel.pair b x:ℚ) = q*(x k:ℚ)+dot row (rational x) := by
    simp only [CubicShortKernel.pair,Int.cast_sum,Int.cast_mul,entry,add_mul,Finset.sum_add_distrib,dot,rational]
    simp [mul_ite,ite_mul]
  change 0<A ∧ _
  constructor
  · have ps : (0:ℚ)<s k := by exact_mod_cast data.1
    have pa := data.2.1
    have hp : (0:ℚ)<(A:ℚ) := by rw [qEq]; dsimp [q]; positivity
    exact_mod_cast hp
  · intro x; change 2*F x=A*((x k)^2-x k)+2*(c+CubicShortKernel.pair b x)
    apply (Int.cast_injective (α:=ℚ)); push_cast; rw [rep,qEq,lin,cEq]; ring

def fieldBits (S R : ℕ) := CubicAffineDifferenceHeight.bits S R+7

theorem sizes (g : Input 4) (s : Point 4) (k : Fin 4) (S R : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S)
    (sb : ∀ j,|s j|≤(2:ℤ)^R) : let F := back g s
    let c := F 0
    let b (i : Fin 4) := F (axisZ i)-c
    let A := F (axisZ k+axisZ k)-2*F (axisZ k)+c
    |c|≤(2:ℤ)^fieldBits S R ∧ (∀ i,|b i|≤(2:ℤ)^fieldBits S R) ∧ |A|≤(2:ℤ)^fieldBits S R := by
  let T := CubicAffineDifferenceHeight.bits S R
  have h := (CubicIntegerDifference.mass g (-s) R (fun i => by simpa using sb i)).trans
    (mul_le_mul_of_nonneg_left m (by positivity))
  rw [←pow_add] at h
  have small (x : Point 4) (sz : ∀ i,|x i|≤2) : |back g s x|≤(2:ℤ)^(T+3) := by
    rw [at_zero,abs_neg]
    have u := CubicConcaveDirection.eval_bound (diff g (-s)) x 1 sz
    apply u.trans; rw [pow_add]; change (2:ℤ)^3*_≤2^T*2^3
    exact (mul_le_mul_of_nonneg_left h (by decide : (0:ℤ)≤2^3)).trans_eq (mul_comm ..)
  have e (i j : Fin 4) : |axisZ i j|≤2 := by by_cases h : j=i <;> simp [axisZ,h]
  have x := small 0 (by simp)
  have y (i) := small (axisZ i) (e i)
  have z := small (axisZ k+axisZ k) (fun i => by by_cases h : i=k <;> simp [axisZ,h])
  let B : ℤ := 2^(T+3)
  have top : (2:ℤ)^fieldBits S R=16*B := by
    change (2:ℤ)^(T+7)=16*2^(T+3); rw [show T+7=(T+3)+4 by omega,pow_add]; ring
  rw [top]; simp only [abs_le] at x y z ⊢
  change -B≤_ ∧ _≤B at x z
  have yi (i) : -B≤back g s (axisZ i) ∧ back g s (axisZ i)≤B := y i
  have bp : 0≤B := by dsimp [B]; positivity
  constructor
  · omega
  constructor
  · intro i; have h := yi i; omega
  · have h := yi k; omega
end CubicScalarJetHeight
