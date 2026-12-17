import CubicSignedFacet
import CubicFloorTaylor
namespace CubicPrescribedFacetSlice
open CubicPolyhedra CubicIntegerJets CubicIntegralChart CubicCompactInequality CubicDeformedBox
open CubicQuadraticThreshold CubicShiftedJets CubicScalarDifference TernarySlices RationalProjection
open Filter Topology

private theorem tail (v : ℝ) {u : ℝ} (up : 0<u) : ∀ᶠ m : ℕ in atTop, v≤(m:ℝ)*u := by
  obtain ⟨N,hn⟩ := exists_nat_gt (v/u)
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (div_le_iff₀ up).mp (hn.le.trans (by exact_mod_cast hm))

/-- Once the given shear multiple beats the rounding error, that exact
integer normal level contains arbitrarily low lattice values. -/
theorem fixed (g : Input 4) (d : V 4) (boxd : d∈box 4)
    (cop : ∀ x : V 4,(∀ i,0≤x i) → 0≤value (part 3 g) x)
    (zero : value (part 3 g) d=0) (quad : value (part 2 g) d=0)
    (k : Fin 4) (s : Point 4) (a : ℚ) (p : TernaryQuadratic.Aff 4)
    (data : DifferenceData (objective g) k s a p) (dz : d k=0) (pos : ∀ i,i≠k → 0<d i)
    (j : ℕ) (slope : 3*(CubicPolarChart.mass g:ℝ)<(j:ℝ)*(∑ i,(p.a i:ℝ)*d i))
    (B : ℤ) : ∃ y : Point 4,nonneg y ∧ y k=(j:ℤ)*s k ∧ evalZ g y<B := by
  let M := (CubicPolarChart.mass g:ℝ)
  let u := ∑ i,(p.a i:ℝ)*d i
  let R := ∑ i,|(p.a i:ℝ)|
  let x (m : ℕ) (i : Fin 4) : ℤ := ⌊(m:ℝ)*d i⌋
  have base (m : ℕ) : x m k=0 := by simp [x,dz]
  have cost (m : ℕ) : (evalZ g (x m):ℝ)≤M+(m:ℝ)*(3*M) := by
    have bd := (CubicFloorTaylor.floor_bound g d boxd cop zero (m:ℤ) (Int.natCast_nonneg _)).2.2
    simpa only [quad,mul_zero,add_zero,Int.cast_natCast,CubicIntegerDifference.eval_int] using bd
  have near (m : ℕ) (i) : |(x m i:ℝ)-(m:ℝ)*d i|≤1 := by
    have hi := Int.floor_le ((m:ℝ)*d i); have lo := Int.lt_floor_add_one ((m:ℝ)*d i)
    dsimp only [x]; rw [abs_le]; constructor <;> linarith
  have row (m : ℕ) : (m:ℝ)*u-R≤(dot p.a (rational (x m)):ℝ) := by
    have bounds (i) : -|(p.a i:ℝ)|≤(p.a i:ℝ)*((x m i:ℝ)-(m:ℝ)*d i) := by
      have h := mul_le_mul_of_nonneg_left (near m i) (abs_nonneg (p.a i:ℝ))
      rw [←abs_mul,mul_one] at h; exact (abs_le.mp h).1
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bounds i)
    simp only [u,R,dot,rational,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,Finset.mul_sum]
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_neg_distrib,mul_left_comm (p.a _:ℝ) (m:ℝ)] at h
    linarith only [h]
  let v := j • s
  have feasible : ∀ᶠ m : ℕ in atTop,nonneg (x m+v) := by
    apply eventually_all.mpr
    intro i; by_cases eq : i=k
    · subst i; filter_upwards with m
      change 0≤x m k+(j • s) k
      rw [base,zero_add,Pi.smul_apply,nsmul_eq_mul]; exact mul_nonneg (Int.natCast_nonneg _) data.1.le
    · filter_upwards [tail (1-(v i:ℝ)) (pos i eq)] with m large
      have low := (abs_le.mp (near m i)).1
      change 0≤x m i+v i; exact_mod_cast (show 0≤(x m i:ℝ)+(v i:ℝ) by linarith)
  obtain ⟨c,eq⟩ := CubicSignedFacet.iterated_shear _ k s a p data j
  have gap : 0<(j:ℝ)*u-3*M := sub_pos.mpr slope
  obtain ⟨m,fe,large⟩ := (feasible.and (tail (M+(j:ℝ)*R+(c:ℝ)-(B:ℝ)+1) gap)).exists
  refine ⟨x m+v,fe,by simp [base,v],?_⟩
  have id := eq (x m) (base m)
  rw [←correct_eval,←correct_eval] at id
  have realId := congrArg (fun q : ℚ => (q:ℝ)) id
  push_cast at realId
  have lower := mul_le_mul_of_nonneg_left (row m) (Nat.cast_nonneg (α:=ℝ) j)
  push_cast at lower
  exact_mod_cast (show (evalZ g (x m+j • s):ℝ)<B by nlinarith only [large,realId,lower,cost m])
end CubicPrescribedFacetSlice
