import CubicHalfspaceDescent

/-! Feasible descent on sheared scalar normals. Translation can have
either sign in the other coordinates. Points where the translation would
leave the orthant have already entered a lower-rank coordinate slab. -/
namespace CubicFacetTranslation
open CubicPolyhedra CubicDifferences CubicHalfspaceDescent TernarySlices
open RationalProjection OneRecessionDirection IntegerLineOptimizer CubicFiberReduction

structure Data (n : ℕ) where
  axis : Fin n
  step : Point n
  width : ℕ
deriving Encodable

def exterior {n} (W : ℕ) : HPoly n :=
  (List.finRange n).map fun i => ⟨-(OneRecessionDirection.axis i),-(W:ℚ)⟩

theorem exterior_spec {n} (W : ℕ) (x : Point n) :
    inPoly (exterior W) (rational x) ↔ ∀ i,(W:ℤ)≤x i := by
  simp [exterior,inPoly,neg_dot,axis_eval,rational]
  constructor <;> intro h i <;> exact_mod_cast h i

def check {n} (f : Objective n) (s : Data n) :=
  decide (0<s.step s.axis ∧ ∀ i,s.step i≤(s.width:ℤ)) &&
    nonnegative (delta (scale (-1) f) (-s.step)) (exterior s.width)

theorem check_iff {n} (f : Objective n) (s : Data n) : check f s=true ↔
    0<s.step s.axis ∧ (∀ i,s.step i≤(s.width:ℤ)) ∧
    ∀ x : Point n,(∀ i,(s.width:ℤ)≤x i) → evaluate f (x-s.step)≤evaluate f x := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,nonnegative_spec _ _ (delta_low (scale (-1) f) (-s.step)),
    exterior_spec,delta_eval,eval_scale,neg_one_mul,sub_nonneg,neg_le_neg_iff,sub_eq_add_neg,and_assoc]
  simp only [neg_neg,neg_add_eq_sub,sub_nonneg]

theorem representative {n} (f : Objective n) (s : Data n) (ok : check f s=true)
    (x : Point n) (nn : nonneg x) :
    ∃ y,Covered (faces (fun _ : Fin n => (s.width:ℤ))) y ∧ evaluate f y≤evaluate f x := by
  classical
  by_cases h : ∀ i,(s.width:ℤ)≤x i
  · obtain ⟨pj,bound,decrease⟩ := (check_iff ..).1 ok
    have hy : nonneg (x-s.step) := fun i => sub_nonneg.mpr ((bound i).trans (h i))
    obtain ⟨y,fy,le⟩ := representative f s ok (x-s.step) hy
    exact ⟨y,fy,le.trans (decrease x h)⟩
  · push_neg at h
    exact ⟨x,(faces_spec ..).2 ⟨nn,by simpa using h⟩,le_rfl⟩
termination_by (x s.axis).toNat
decreasing_by
  have a := ((check_iff f s).1 ok).1
  have b := nn s.axis
  have c := hy s.axis
  change 0≤x s.axis-s.step s.axis at c
  change (x s.axis-s.step s.axis).toNat<(x s.axis).toNat
  omega

def atWidth (f : Objective 4) (W : ℕ) :=
  onUnion RankThreeMinimum.solve f (faces (fun _ : Fin 4 => (W:ℤ)))

attribute [local irreducible] RankThreeMinimum.solve onUnion

theorem atWidth_correct (f : Objective 4) (s : Data 4) (ok : check f s=true) :
    Correct (evaluate f) nonneg (atWidth f s.width) := by
  apply BinaryQuadraticMinimum.dominated
    (onUnion_correct RankThreeMinimum.solve f (fun A h => RankThreeMinimum.solve_correct _ _ (by omega))
      _ (faces_drop _)) (fun x hx => ((faces_spec ..).1 hx).1)
  exact representative f s ok

theorem quadratic_tail (a b c : ℚ) (ha : 0<a) :
    ∃ W : ℕ,∀ z : ℚ,(W:ℚ)≤z → 0≤a*z^2+b*z+c := by
  obtain ⟨W,hw⟩ := exists_nat_gt (1+(|b|+|c|)/a)
  refine ⟨W,fun z hz => ?_⟩
  have hb : 0≤(|b|+|c|)/a := div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) ha.le
  have z1 : 1≤z := by linarith
  have az : |b|+|c|≤z*a := (div_le_iff₀ ha).1 (by linarith)
  have A := mul_nonneg (sub_nonneg.mpr az) (show 0≤z by linarith)
  have B := mul_nonneg (sub_nonneg.mpr z1) (abs_nonneg c)
  have C := mul_nonneg (show 0≤|b|+b by linarith [neg_abs_le b]) (show 0≤z by linarith)
  nlinarith only [A,B,C,neg_abs_le c]

/-- A positive quadratic scalar variation may be accompanied by any
term bounded below on the orthant. The cutoff and step are found by search. -/
theorem eventually_checks {n} (f : Objective n) (j : Fin n) (v : Point n) (vj : 0<v j)
    (a b c : ℚ) (ha : 0<a)
    (lower : ∀ x : Point n,nonneg x →
      a*(x j:ℚ)^2+b*(x j:ℚ)+c≤evaluate f x-evaluate f (x-v)) :
    ∃ s : Data n,check f s=true := by
  obtain ⟨W,hw⟩ := quadratic_tail a b c ha
  let B := W + ∑ i,(v i).natAbs
  have wide (i) : v i≤(B:ℤ) := by
    have hi := Finset.single_le_sum (f:=fun i => (v i).natAbs) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    have hu : (v i).natAbs≤B := hi.trans (Nat.le_add_left ..)
    exact (le_abs_self _).trans (by simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr hu)
  refine ⟨⟨j,v,B⟩,(check_iff ..).2 ⟨vj,wide,fun x hx => ?_⟩⟩
  have hW : W≤B := Nat.le_add_right .. 
  have hh : (W:ℚ)≤x j := by exact_mod_cast (Int.ofNat_le.mpr hW).trans (hx j)
  have nn : nonneg x := fun i => (Int.natCast_nonneg B).trans (hx i)
  exact sub_nonneg.mp ((hw _ hh).trans (lower x nn))

/-- A rational shear may clear to a lattice step of any positive length.
The other three lattice coordinates and the objective on its fibers are arbitrary. -/
theorem split_cubic {n} (f : Objective n) (j : Fin n) (v : Point n) (vj : 0<v j)
    (g : Point n → ℚ) (invariant : ∀ x,g (x-v)=g x) (a b c : ℚ) (ha : 0<a)
    (shape : ∀ x : Point n,evaluate f x=g x+a*(x j:ℚ)^3+b*(x j:ℚ)^2+c*(x j:ℚ)) :
    ∃ s : Data n,check f s=true := by
  let k : ℚ := v j
  have hk : 0<k := by dsimp [k]; exact_mod_cast vj
  apply eventually_checks f j v vj (3*a*k) (2*b*k-3*a*k^2) (a*k^3-b*k^2+c*k) (by positivity)
  intro x _
  rw [shape,shape,invariant]
  simp only [Pi.sub_apply,Int.cast_sub]
  dsimp only [k]; apply le_of_eq; ring

def solve (f : Objective 4) (h : ∃ s : Data 4,check f s=true) :=
  atWidth f (Encodable.choose h).width

theorem solve_correct (f : Objective 4) (h : ∃ s : Data 4,check f s=true) :
    Correct (evaluate f) nonneg (solve f h) :=
  atWidth_correct f _ (Encodable.choose_spec h)

end CubicFacetTranslation

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicFacetTranslation.exterior_spec,
    `CubicFacetTranslation.check_iff,
    `CubicFacetTranslation.representative,
    `CubicFacetTranslation.atWidth_correct,
    `CubicFacetTranslation.eventually_checks,
    `CubicFacetTranslation.split_cubic,
    `CubicFacetTranslation.solve_correct]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
