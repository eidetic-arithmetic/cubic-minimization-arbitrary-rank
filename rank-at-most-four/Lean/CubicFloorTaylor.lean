import CubicGeometricJets

namespace CubicFloorTaylor
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality
open CubicStationaryContact CubicCriticalTail CubicSecondOrder CubicQuadraticThreshold
variable {n : ℕ}

theorem estimates (f : Input (n+1)) (e d : CubicDeformedBox.V (n+1))
    (E : ∀ i,|e i|≤1) (D : ∀ i,|d i|≤1) :
    |CubicStationaryContact.eval (objective f) e|≤(CubicPolarChart.mass f:ℝ) ∧
    |first (objective f) e d|≤3*(CubicPolarChart.mass f:ℝ) := by
  have prod {a b : ℝ} (ha : |a|≤1) (hb : |b|≤1) : |a*b|≤1 := by
    rw [abs_mul]; simpa using mul_le_mul ha hb (abs_nonneg _) zero_le_one
  have vm (m : Monomial (n+1)) : |CubicStationaryContact.mon e m|≤1 := by
    cases m with
    | constant => simp [CubicStationaryContact.mon]
    | linear i => exact E i
    | quadratic i j => exact prod (E i) (E j)
    | cubic i j k => exact prod (prod (E i) (E j)) (E k)
  have fm (m : Monomial (n+1)) : |firstMon e d m|≤3 := by
    cases m with
    | constant => simp [firstMon,jetTerm,dqMon]
    | linear i => simpa [firstMon,jetTerm,dqMon] using (D i).trans (by norm_num : (1:ℝ)≤3)
    | quadratic i j =>
      simp only [firstMon,jetTerm,dqMon,zero_add,add_zero]
      exact (abs_add_le ..).trans (by linarith only [prod (E i) (D j),prod (D i) (E j)])
    | cubic i j k =>
      simp only [firstMon,jetTerm,dqMon,add_zero]
      have a := prod (prod (D i) (E j)) (E k)
      have b := prod (prod (E i) (D j)) (E k)
      have c := prod (prod (E i) (E j)) (D k)
      exact (abs_add_le ..).trans (by linarith only [a,b,c,abs_add_le (d i*e j*e k) (e i*d j*e k)])
  induction f with
  | nil => simp [CubicStationaryContact.eval,first,objective,CubicPolarChart.mass]
  | cons t f ih =>
    have ev := mul_le_mul_of_nonneg_left (vm t.2) (abs_nonneg (t.1:ℝ))
    have de := mul_le_mul_of_nonneg_left (fm t.2) (abs_nonneg (t.1:ℝ))
    simp only [objective,CubicStationaryContact.eval,first,CubicPolarChart.mass,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_abs,Rat.cast_intCast] at ih ⊢
    constructor <;> apply (abs_add_le ..).trans <;> rw [abs_mul] <;> linarith only [ih.1,ih.2,ev,de]

/-- The floor error has a nonpositive contribution to the quadratic-in-scale
Taylor coefficient at every copositive leading zero on the closed orthant. -/
theorem floor_bound (f : Input (n+1)) (d : CubicDeformedBox.V (n+1)) (D : d∈box (n+1))
    (cop : ∀ x : CubicDeformedBox.V (n+1),(∀ i,0≤x i) → 0≤value (CubicShiftedJets.part 3 f) x)
    (z : value (CubicShiftedJets.part 3 f) d=0) (T : ℤ) (tp : 0≤T) :
    let y : Point (n+1) := fun i => ⌊(T:ℝ)*d i⌋
    TernarySlices.nonneg y ∧ (∀ i,y i≤T) ∧
      value f (real y)≤(CubicPolarChart.mass f:ℝ)+(T:ℝ)*(3*(CubicPolarChart.mass f:ℝ))+
      (T:ℝ)^2*value (CubicShiftedJets.part 2 f) d := by
  let y : Point (n+1) := fun i => ⌊(T:ℝ)*d i⌋
  let e := fun i => (y i:ℝ)-(T:ℝ)*d i
  have tr : (0:ℝ)≤T := by exact_mod_cast tp
  have lo (i) : (y i:ℝ)≤(T:ℝ)*d i := Int.floor_le _
  have hi (i) : (T:ℝ)*d i<(y i:ℝ)+1 := Int.lt_floor_add_one _
  have db (i) : |d i|≤1 := by rw [abs_of_nonneg (D.1 i)]; exact D.2 i
  have eb (i) : |e i|≤1 := abs_le.mpr (by dsimp [e]; constructor <;> linarith only [lo i,hi i])
  have co : copositive (objective f) := fun x nn => (CubicGeometricJets.leading f x) ▸ cop x nn
  have zero := (CubicGeometricJets.leading f d).symm.trans z
  have pos := CubicCriticalTail.inward_nonneg (objective f) co D.1
    (u:=fun i => 0+(-1)*e i) (fun i => by dsimp [e]; linarith only [lo i]) zero
  rw [deriv_mix] at pos
  have dv : derivH (objective f) d e≤0 := by linarith only [pos]
  have exact := CubicStationaryContact.line (objective f) e d (T:ℝ)
  have pathEq : path e (T:ℝ) d=castPoint y := by funext i; dsimp [path,e,castPoint]; ring
  rw [pathEq,lattice,←correct_eval,Rat.cast_intCast,←CubicIntegerDifference.eval_int,zero,mul_zero,add_zero,←CubicGeometricJets.quadratic] at exact
  have b := estimates f e d eb db
  refine ⟨fun i => Int.floor_nonneg.mpr (mul_nonneg tr (D.1 i)),fun i => ?_,?_⟩
  · have h : (y i:ℝ)≤T := (lo i).trans (by simpa using mul_le_mul_of_nonneg_left (D.2 i) tr)
    exact_mod_cast h
  · have p := mul_le_mul_of_nonneg_left ((le_abs_self _).trans b.2) tr
    have q := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (T:ℝ)) dv
    linarith only [exact,p,q,(le_abs_self _).trans b.1]

end CubicFloorTaylor
