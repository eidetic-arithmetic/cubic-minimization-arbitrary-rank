import CubicFourSearch
import CubicTwoControlCones

/-! A rational halfspace isolates the regular portion of a four-ray chart.
On the opposite side a checked lattice step reaches that halfspace or a
bounded-width coordinate slab. The cut need not be invariant under the step. -/
namespace CubicClippedFacet
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction CubicFourSearch
open TernarySlices RationalProjection IntegerLineOptimizer CubicFiberReduction
open CubicFacetTranslation CubicDifferences OneRecessionDirection CubicSingularJoins
open CubicBoundaryComparison CubicCriticalTail TernaryLeading

abbrev Row := Fin 4 → ℚ
def positiveSide (q : Row) : HPoly 4 := ⟨-q,0⟩::orthant 4
def negativeSide (q : Row) (W : ℕ) : HPoly 4 := ⟨q,0⟩::exterior W

theorem positive_spec (q : Row) (x : Point 4) :
    inPoly (positiveSide q) (rational x) ↔ 0≤dot q (rational x) ∧ nonneg x := by
  change ((∀ r∈(⟨-q,0⟩::orthant 4),dot r.coeff (rational x)≤r.rhs)) ↔ _
  simp only [List.forall_mem_cons,neg_dot,neg_nonpos]; exact and_congr_right (fun _ => orthant_spec x)

theorem negative_spec (q : Row) (W : ℕ) (x : Point 4) :
    inPoly (negativeSide q W) (rational x) ↔ dot q (rational x)≤0 ∧ ∀ i,(W:ℤ)≤x i := by
  change ((∀ r∈(⟨q,0⟩::exterior W),dot r.coeff (rational x)≤r.rhs)) ↔ _
  simp only [List.forall_mem_cons]; exact and_congr_right (fun _ => exterior_spec W x)

structure Plan where
  row : Row
  step : Point 4
  axis : Fin 4
  width : ℕ
  fuel : ℕ
deriving Encodable

def allowed (f : Objective 4) (p : Plan) :=
  decide (0<p.step p.axis ∧ ∀ i,p.step i≤(p.width:ℤ)) &&
  CubicHalfspaceDescent.nonnegative (delta (scale (-1) f) (-p.step)) (negativeSide p.row p.width)

theorem allowed_iff (f : Objective 4) (p : Plan) : allowed f p=true ↔
    0<p.step p.axis ∧ (∀ i,p.step i≤(p.width:ℤ)) ∧
    ∀ x : Point 4,dot p.row (rational x)≤0 → (∀ i,(p.width:ℤ)≤x i) →
      evaluate f (x-p.step)≤evaluate f x := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,CubicHalfspaceDescent.nonnegative_spec _ _
    (delta_low (scale (-1) f) (-p.step)),negative_spec,delta_eval,eval_scale,neg_one_mul,
    neg_neg,sub_nonneg,neg_le_neg_iff,sub_eq_add_neg,and_imp,and_assoc]
  simp only [neg_add_eq_sub,sub_nonneg]

def domain (p : Plan) (x : Point 4) :=
  Covered (faces (fun _ : Fin 4 => (p.width:ℤ))) x ∨ inPoly (positiveSide p.row) (rational x)

theorem representative (f : Objective 4) (p : Plan) (ok : allowed f p=true)
    (x : Point 4) (nn : nonneg x) : ∃ y,domain p y ∧ evaluate f y≤evaluate f x := by
  by_cases pos : 0≤dot p.row (rational x)
  · exact ⟨x,Or.inr ((positive_spec ..).2 ⟨pos,nn⟩),le_rfl⟩
  by_cases deep : ∀ i,(p.width:ℤ)≤x i
  · obtain ⟨up,bound,decrease⟩ := (allowed_iff ..).1 ok
    have yn : nonneg (x-p.step) := fun i => sub_nonneg.mpr ((bound i).trans (deep i))
    obtain ⟨y,hy,le⟩ := representative f p ok (x-p.step) yn
    exact ⟨y,hy,le.trans (decrease _ (le_of_not_ge pos) deep)⟩
  · push_neg at deep
    exact ⟨x,Or.inl ((faces_spec ..).2 ⟨nn,by simpa using deep⟩),le_rfl⟩
termination_by (x p.axis).toNat
decreasing_by
  have _up := ((allowed_iff f p).1 ok).1
  have b := nn p.axis
  have c := yn p.axis
  change 0≤x p.axis-p.step p.axis at c
  change (x p.axis-p.step p.axis).toNat<(x p.axis).toNat
  omega

def trial (f : Objective 4) (p : Plan) : Option (Answer (Point 4)) := do
  if !allowed f p then none else
    let z ← collect f p.fuel (cover (positiveSide p.row))
    pure (merge (evaluate f) (atWidth f p.width) z)

attribute [local irreducible] RankThreeMinimum.solve onUnion collect

theorem trial_sound (f : Objective 4) (p : Plan) (a) (ok : trial f p=some a) :
    Correct (evaluate f) nonneg a := by
  cases ha : allowed f p <;> simp only [trial,ha,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    if_true,if_false,reduceCtorEq] at ok
  cases eq : collect f p.fuel (cover (positiveSide p.row)) with
  | none => simp [eq] at ok
  | some z =>
    simp [eq] at ok; subst a
    have pos := collect_sound f p.fuel _ z eq
    have half : Correct (evaluate f) (fun x => inPoly (positiveSide p.row) (rational x)) z := by
      simpa only [(cover_correct _).2] using pos
    have border := onUnion_correct RankThreeMinimum.solve f (fun A h => RankThreeMinimum.solve_correct _ _ (by omega))
      (faces (fun _ : Fin 4 => (p.width:ℤ))) (faces_drop _)
    exact BinaryQuadraticMinimum.dominated (merge_correct border half)
      (fun x hx => hx.elim (fun h => ((faces_spec ..).1 h).1) (fun h => ((positive_spec ..).1 h).2))
      (representative f p ha)

open OrthantRayTransfer in
private noncomputable def rayMap (c : Cell 4) : (Fin c.rays.length → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := OrthantRayTransfer.linear c
  map_add' := by intro x y; simp [OrthantRayTransfer.linear,add_smul,Finset.sum_add_distrib]
  map_smul' := by intro t x; simp [OrthantRayTransfer.linear,Finset.smul_sum,smul_smul]

/-- A nonzero singular direction in a full-dimensional cell maps to a
nonzero singular direction of the original cubic in the clipped cone. -/
theorem regular_clip (f : Objective 4) (A : HPoly 4)
    (escape : ∀ y∈realRecession A,y≠0 → ¬singular f y) :
    ∀ c∈cover A,Chart c.rays.length (pullback c f) := by
  intro c hc
  have ind := ((cover_correct A).1 c hc).2.2.1
  have cap : c.rays.length≤4 := by simpa using ind.fintype_card_le_finrank
  unfold Chart; split <;> rename_i e
  · intro _ _; apply Or.inl
    let L := rayMap c
    have inject : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
      (fun x h => by by_contra nz; exact OrthantRayTransfer.linear_ne_zero c ind nz h))
    have surj : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [e] : Module.finrank ℝ (Fin c.rays.length → ℝ)=Module.finrank ℝ (Fin 4 → ℝ))).mp inject
    let T : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin c.rays.length → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ (finCongr e)
    let g : Objective 4 := e ▸ pullback c f
    have value (x : Fin 4 → ℝ) : form g x=form f (L (T x)) := by
      have tr {n m : ℕ} (h : n=m) (o : Objective n) (x : Fin m → ℝ) :
          form (h ▸ o) x=form o ((LinearEquiv.funCongrLeft ℝ ℝ (finCongr h)) x) := by subst m; rfl
      rw [tr e (pullback c f),TernaryCoerciveCells.leading_pullback]; rfl
    intro x face _ dg
    have nn (i) : 0≤T x i := (face.1 _).1
    have xn : x≠0 := by rintro rfl; obtain ⟨i,h⟩ := face.2; simp at h
    have nz : L (T x)≠0 := fun z => xn (T.injective ((inject (z.trans (map_zero L).symm)).trans (map_zero T).symm))
    apply escape _ (OrthantRayTransfer.linear_recession A c hc nn) nz
    intro w
    obtain ⟨v,rfl⟩ := (surj.comp T.surjective) w
    have h := derivative g x v
    have eq (t : ℝ) : form g (fun i => x i+t*v i)=form f (fun i => L (T x) i+t*L (T v) i) := by
      change form g (x+t • v)=_; rw [value,map_add,map_smul,map_add,map_smul]; rfl
    simp_rw [eq] at h
    exact (CubicTwoControlCones.derivative_polar ..).symm.trans
      ((derivative f (L (T x)) (L (T v))).unique h |>.trans (dg v))
  · omega

theorem recession_spec (q : Row) (y : Fin 4 → ℝ) (hy : y∈realRecession (positiveSide q)) :
    0≤∑ i,(q i:ℝ)*y i ∧ ∀ i,0≤y i := by
  have row := hy ⟨-q,0⟩ List.mem_cons_self
  simp only [Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib,neg_nonpos] at row
  refine ⟨row,fun i => ?_⟩
  have h := hy ⟨-axis i,0⟩ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
  simpa [axis,apply_ite Rat.cast,ite_mul] using h

theorem cut_complete (f : Objective 4) (q : Row) (v : Point 4) (k : Fin 4) (up : 0<v k)
    (a b c : ℚ) (ha : 0<a)
    (lower : ∀ x : Point 4,dot q (rational x)≤0 →
      a*(x k:ℚ)^2+b*(x k:ℚ)+c≤evaluate f x-evaluate f (x-v))
    (regular : ∀ y∈realRecession (positiveSide q),y≠0 → ¬singular f y) :
    ∃ p z,trial f p=some z := by
  obtain ⟨W,hW⟩ := CubicFacetTranslation.quadratic_tail a b c ha
  let B := W+∑ i,(v i).natAbs
  have bound (i) : v i≤(B:ℤ) := by
    have hi := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => (v i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h : (v i).natAbs≤B := hi.trans (Nat.le_add_left ..)
    exact (le_abs_self _).trans (by simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr h)
  obtain ⟨N,tail⟩ := collect_complete f (cover (positiveSide q)) (regular_clip f _ regular)
  obtain ⟨ans,he⟩ := tail N le_rfl
  let p : Plan := ⟨q,v,k,B,N⟩
  have ok : allowed f p=true := by
    apply (allowed_iff ..).2
    refine ⟨up,bound,fun x sx deep => ?_⟩
    have wide : (W:ℤ)≤x k := (Int.ofNat_le.mpr (Nat.le_add_right W _)).trans (deep k)
    exact sub_nonneg.mp ((hW _ (by exact_mod_cast wide)).trans (lower x sx))
  refine ⟨p,merge (evaluate f) (atWidth f B) ans,?_⟩
  simp [trial,ok,p,he]

end CubicClippedFacet
