import CubicBinaryProfile
import CubicGeometricJets

namespace CubicBinaryCriticalHeight
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open CubicBinaryProfile CubicChartWitness BinaryCriticalRays CubicCriticalTail
def rayBits (S : ℕ) := 2*S+4

private theorem orient (q : ℚ) (a b H : ℤ) (nz : b≠0) (rat : q=(a:ℚ)/b) (ha : |a|≤H) (hb : |b|≤H) :
    ∃ p d : ℤ,0<d ∧ q=(p:ℚ)/d ∧ |p|≤H ∧ |d|≤H := by
  by_cases pos : 0<b
  · exact ⟨a,b,pos,rat,ha,hb⟩
  · exact ⟨-a,-b,by omega,by simpa using rat,by simpa using ha,by simpa using hb⟩

theorem direction (f : Input 2) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (nonzero : Nonzero (profile f)) (cop : ∀ x : V 2,(∀ i,0≤x i) → 0≤value (part 3 f) x)
    (x : V 2) (s : Shell x) (zero : value (part 3 f) x=0) :
    ∃ (v : Point 2) (r : ℝ),0<r ∧ castPoint v=(fun i => r*x i) ∧ ∀ i,|v i|≤(2:ℤ)^rayBits S := by
  have one : (1:ℤ)≤2^rayBits S := one_le_pow₀ (by decide)
  have x0 := s.1.1 0; have x1 := s.1.1 1
  by_cases a0 : x 0=0
  · have h : x 1=1 := by obtain ⟨j,h⟩ := s.2; fin_cases j <;> first | exact h | change x 0=1 at h; linarith only [h,a0]
    refine ⟨![0,1],1,zero_lt_one,?_,?_⟩
    · funext i; fin_cases i <;> simp [castPoint,a0,h]
    · intro i; fin_cases i <;> simp <;> omega
  by_cases a1 : x 1=0
  · have h : x 0=1 := by obtain ⟨j,h⟩ := s.2; fin_cases j <;> first | exact h | change x 1=1 at h; linarith only [h,a1]
    refine ⟨![1,0],1,zero_lt_one,?_,?_⟩
    · funext i; fin_cases i <;> simp [castPoint,a1,h]
    · intro i; fin_cases i <;> simp <;> omega
  have xp : 0<x 0 := lt_of_le_of_ne x0 (Ne.symm a0)
  have yp : 0<x 1 := lt_of_le_of_ne x1 (Ne.symm a1)
  let P := profile f
  have cp : Copositive P := by
    intro a b ha hb
    let z : V 2 := ![a,b]
    have nn (i) : 0≤z i := by fin_cases i <;> assumption
    simpa [P,z,form_eq] using cop z nn
  have hz : form P (x 0) (x 1)=0 := by rw [←form_eq]; exact zero
  have h : form P 1 (x 1/x 0)=0 := by
    have h := homogeneous P (x 0) 1 (x 1/x 0)
    rw [mul_one,show x 0*(x 1/x 0)=x 1 by field_simp,hz] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ a0)
  obtain ⟨q,rep,val⟩ := interior_slope P nonzero cp (div_pos yp xp) h
  let M : ℤ := 2^S
  have imp (i j) : |CubicBinaryProfile.coeff f i j|≤M := (size ..).trans m
  obtain ⟨a,b,nz,eq,ua,ub⟩ := fraction _ _ _ _ M (one_le_pow₀ (by decide)) (imp 0 3) (imp 1 2)
    (imp 2 1) (imp 3 0) q rep
  obtain ⟨p,d,dp,eq,hp,hd⟩ := orient q a b _ nz eq ua ub
  have dr : (0:ℝ)<d := by exact_mod_cast dp
  have qr : (q:ℝ)=(p:ℝ)/d := by exact_mod_cast eq
  have ratio : (p:ℝ)/d=x 1/x 0 := qr.symm.trans val
  have cross := (div_eq_div_iff dr.ne' a0).mp ratio
  refine ⟨![d,p],(d:ℝ)/x 0,div_pos dr xp,?_,?_⟩
  · funext i; fin_cases i
    · simp [castPoint,a0]
    · simp only [castPoint,Matrix.cons_val_one,Matrix.head_cons]; field_simp; linarith only [cross]
  · have bound : 10*M^2≤(2:ℤ)^rayBits S := by
      rw [rayBits,pow_add,Nat.mul_comm 2 S,pow_mul]; dsimp [M]; norm_num; nlinarith only [sq_nonneg ((2:ℤ)^S)]
    intro i; fin_cases i <;> first | exact hd.trans bound | exact hp.trans bound

theorem critical (f : Input 2) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (nonzero : Nonzero (profile f)) (cop : ∀ x : V 2,(∀ i,0≤x i) → 0≤value (part 3 f) x)
    (x : V 2) (s : Shell x) (zero : value (part 3 f) x=0) (inw : value (inward f) x=0)
    (bad : value (part 2 f) x≤0) :
    ∃ v : Point 2,CubicCriticalTail.critical (objective f) v ∧ ∀ i,|v i|≤(2:ℤ)^rayBits S := by
  obtain ⟨v,r,p,e,sz⟩ := direction f S m nonzero cop x s zero
  exact ⟨v,CubicGeometricJets.scaled_critical f x s zero inw bad v r p e,sz⟩

end CubicBinaryCriticalHeight
