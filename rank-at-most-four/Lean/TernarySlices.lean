import TwoRecessionDirections
import CubicDifferences

/-! Exact minimization on bounded-width slabs inside a three-variable
problem. The objective can still be a general cubic on each slab. -/
namespace TernarySlices
open CubicPolyhedra RationalProjection OneRecessionDirection IntegerLineOptimizer

abbrev HPoly (n : ℕ) := List (Inequality n)
def axisZ {n : ℕ} (i : Fin n) : Point n := fun j => if j=i then 1 else 0
def orthant (n : ℕ) : HPoly n := (List.finRange n).map fun i => ⟨-(axis i),0⟩
def nonneg {n : ℕ} (x : Point n) := ∀ i, 0≤x i

theorem neg_dot {n : ℕ} (a x : Fin n → ℚ) : dot (-a) x = -dot a x := by
  simp [dot,neg_mul,Finset.sum_neg_distrib]
theorem orthant_spec {n : ℕ} (x : Point n) : inPoly (orthant n) (rational x) ↔ nonneg x := by
  simp [orthant,nonneg,inPoly,neg_dot,axis_eval,rational]

def slab {n : ℕ} (a : Fin n → ℚ) (l u : ℚ) (A : HPoly n) : HPoly n :=
  ⟨a,u⟩::⟨-a,-l⟩::A

theorem slab_spec {n : ℕ} (a : Fin n → ℚ) (l u : ℚ) (A : HPoly n) (x : Point n) :
    inPoly (slab a l u A) (rational x) ↔
    (l≤dot a (rational x) ∧ dot a (rational x)≤u) ∧ inPoly A (rational x) := by
  simp [slab,inPoly,neg_dot]; tauto

def functional {n : ℕ} (a : Fin n → ℚ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, (a i:ℝ)*x i
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.mul_sum,mul_left_comm]

theorem slab_rank (a : Fin 3 → ℚ) (ha : a≠0) (l u : ℚ) (A : HPoly 3) :
    rank (slab a l u A) ≤ 2 := by
  let L := functional a
  have hs : Submodule.span ℝ (realRecession (slab a l u A)) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    intro x hx
    have h₁ := hx ⟨a,u⟩ (by simp [slab])
    have h₂ := hx ⟨-a,-l⟩ (by simp [slab])
    change (∑ i, (a i:ℝ)*x i)=0
    simp only [Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib,neg_nonpos] at h₂
    exact le_antisymm h₁ h₂
  have hk : LinearMap.ker L ≠ ⊤ := by
    intro he
    apply ha; funext i
    let v : Fin 3 → ℝ := fun j => if j=i then 1 else 0
    have hm : v∈LinearMap.ker L := he ▸ Submodule.mem_top
    change (∑ j, (a j:ℝ)*v j)=0 at hm
    simpa [v,mul_ite] using hm
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hk)
  have hdim : Module.finrank ℝ (⊤ : Submodule ℝ (Fin 3 → ℝ)) = 3 := by simp
  unfold rank
  have hs' := Submodule.finrank_mono hs
  omega

deriving instance DecidableEq for RationalProjection.Inequality

open IntegerMonoidCover CubicOrthantReduction

def sliceCell (i : Fin 3) (s : ℕ) : Cell 3 :=
  ⟨i.insertNth (s:ℤ) 0,[axisZ (i.succAbove 0),axisZ (i.succAbove 1)]⟩

theorem slice_param (i : Fin 3) (s : ℕ) (z : Fin 2 → ℕ) :
    param (sliceCell i s).anchor (sliceCell i s).rays z = i.insertNth (s:ℤ) (intPoint z) := by
  funext k
  rw [param_sum]
  simp only [sliceCell,Fin.sum_univ_two,List.get_eq_getElem]
  refine Fin.succAboveCases i ?_ (fun j => ?_) k
  · simp [axisZ,Fin.succAbove_ne]
  · fin_cases j <;> simp [axisZ,Fin.succAbove_right_inj,intPoint]

def onSlice (f : Objective 3) (i : Fin 3) (s : ℕ) : Answer (Point 3) :=
  let c := sliceCell i s
  let g := pullback c f
  transport (param c.anchor c.rays) (RankTwoOrthantTransport.fromPairs BinaryCubicOptimizer.solve (CubicDifferences.compact g))

theorem onSlice_correct (f : Objective 3) (i : Fin 3) (s : ℕ) :
    Correct (evaluate f) (fun x => nonneg x ∧ x i=s) (onSlice f i s) := by
  let c := sliceCell i s
  let g := pullback c f
  apply transport_correct (D:=fun _ => True)
  · have h := RankTwoOrthantTransport.fromPairs_correct _ BinaryCubicOptimizer.solve_correct (CubicDifferences.compact g)
    have he (z : Fin 2 → ℕ) : evaluate (CubicDifferences.compact g) (intPoint z)=evaluate f (param c.anchor c.rays z) :=
      (CubicDifferences.compact_eval _ _).trans (pullback_eval c f z)
    simpa only [funext he] using h
  · intro x; constructor
    · rintro ⟨hx,hi⟩
      let z : Fin 2 → ℕ := fun j => (x (i.succAbove j)).toNat
      refine ⟨z,trivial,?_⟩
      rw [slice_param]
      funext k
      refine Fin.succAboveCases i ?_ (fun j => ?_) k
      · simp [hi]
      · simp [intPoint,z,Int.toNat_of_nonneg,hx]; exact hx _
    · rintro ⟨z,_,rfl⟩
      rw [slice_param]
      refine ⟨?_,by simp⟩
      intro k
      exact Fin.succAboveCases i (by simp) (fun j => by simp [intPoint]) k

def levels (a l u : ℚ) : List ℕ :=
  (List.range ((if 0<a then ⌊u/a⌋₊ else ⌊l/a⌋₊)+1)).filter (fun s => decide (l ≤ a*s ∧ a*s ≤ u))

theorem levels_spec {a : ℚ} (ha : a≠0) (l u : ℚ) (s : ℕ) :
    s∈levels a l u ↔ l ≤ a*s ∧ a*s ≤ u := by
  simp only [levels,List.mem_filter,List.mem_range,decide_eq_true_eq,and_iff_right_iff_imp]
  rintro ⟨hl,hu⟩
  apply Nat.lt_succ_of_le
  split <;> rename_i h
  · exact Nat.le_floor ((le_div_iff₀ h).2 (by linarith))
  · exact Nat.le_floor ((le_div_iff_of_neg (lt_of_le_of_ne (le_of_not_gt h) ha)).2 (by linarith))

def collectLevels (f : Objective 3) (i : Fin 3) : List ℕ → Answer (Point 3)
  | [] => .empty
  | s::ss => merge (evaluate f) (onSlice f i s) (collectLevels f i ss)

theorem collect_correct (f : Objective 3) (i : Fin 3) (ss : List ℕ) :
    Correct (evaluate f) (fun x => nonneg x ∧ ∃ s∈ss,x i=s) (collectLevels f i ss) := by
  induction ss with
  | nil => simp [collectLevels,Correct]
  | cons s ss ih =>
    convert merge_correct (onSlice_correct f i s) ih using 2
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    tauto

def scaledAxis (i : Fin 3) (a : ℚ) : Fin 3 → ℚ := fun j => if j=i then a else 0

theorem scaled_eval (i : Fin 3) (a : ℚ) (x : Point 3) :
    dot (scaledAxis i a) (rational x)=a*x i := by simp [dot,scaledAxis,ite_mul,rational]

def coordinate (f : Objective 3) (A : HPoly 3) : Option (Answer (Point 3)) :=
  match A with
  | r::t::rs =>
    let hit := (List.finRange 3).find? fun i => decide
      (r.coeff i≠0 ∧ r.coeff=scaledAxis i (r.coeff i) ∧ t.coeff= -r.coeff ∧ rs=orthant 3)
    hit.map fun i => collectLevels f i (levels (r.coeff i) (-t.rhs) r.rhs)
  | _ => none

theorem coordinate_sound (f : Objective 3) (A : HPoly 3) {a} (ha : coordinate f A=some a) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) a := by
  match A with
  | [] | [_] => cases ha
  | r::t::rs =>
    obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp ha
    have found : decide (r.coeff i≠0 ∧ r.coeff=scaledAxis i (r.coeff i) ∧ t.coeff= -r.coeff ∧ rs=orthant 3)=true := List.find?_some (p:=fun j => decide (r.coeff j≠0 ∧ r.coeff=scaledAxis j (r.coeff j) ∧ t.coeff= -r.coeff ∧ rs=orthant 3)) hi
    obtain ⟨hn,he,ht,hrs⟩ := of_decide_eq_true found
    subst rs
    have dom : (fun x : Point 3 => nonneg x ∧ ∃ s∈levels (r.coeff i) (-t.rhs) r.rhs,x i=(s:ℤ))=
        (fun x => inPoly (r::t::orthant 3) (rational x)) := by
      funext x; apply propext
      have hd : dot r.coeff (rational x)=r.coeff i*x i := by
        calc _ = dot (scaledAxis i (r.coeff i)) (rational x) := congrArg (fun b => dot b (rational x)) he
             _ = _ := scaled_eval .. 
      simp only [inPoly,List.forall_mem_cons]
      change _ ↔ (_ ∧ _ ∧ inPoly (orthant 3) (rational x))
      rw [ht,neg_dot,hd,orthant_spec]
      constructor
      · rintro ⟨hx,s,hs,hi⟩
        obtain ⟨hl,hu⟩ := (levels_spec hn _ _ _).1 hs
        rw [hi]; push_cast
        exact ⟨hu,by linarith,hx⟩
      · rintro ⟨hu,hl,hx⟩
        refine ⟨hx,(x i).toNat,(levels_spec hn _ _ _).2 ?_,(Int.toNat_of_nonneg (hx i)).symm⟩
        have hc : ((x i).toNat:ℚ)=(x i:ℚ) := by exact_mod_cast Int.toNat_of_nonneg (hx i)
        rw [hc]; exact ⟨by linarith,hu⟩
    rw [← dom]; exact collect_correct f i _

def compactPair (f : Objective 2) := BinaryCubicOptimizer.solve (CubicDifferences.compact f)

theorem compactPair_correct (f : Objective 2) :
    Correct (fun z => evaluate f (BinaryCubicEncoding.point z)) (fun _ => True) (compactPair f) := by
  simpa only [CubicDifferences.compact_eval] using BinaryCubicOptimizer.solve_correct (CubicDifferences.compact f)

@[irreducible] def solveSlice (f : Objective 3) (A : HPoly 3) :=
  match coordinate f A with
  | some a => a
  | none => RankTwoOrthantTransport.solve (RankTwoOrthantTransport.fromPairs compactPair) f A

set_option maxHeartbeats 1400000 in
theorem solveSlice_correct (f : Objective 3) (A : HPoly 3) (hr : rank A ≤ 2) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solveSlice f A) := by
  cases he : coordinate f A with
  | none =>
    rw [solveSlice,he]
    exact RankTwoOrthantTransport.solve_pairs_correct compactPair compactPair_correct f A hr
  | some z => rw [solveSlice,he]; exact coordinate_sound f A he

def unionSolve (f : Objective 3) : List (HPoly 3) → Answer (Point 3)
  | [] => .empty
  | A::As => merge (evaluate f) (solveSlice f A) (unionSolve f As)

def Covered {n : ℕ} (As : List (HPoly n)) (x : Point n) := ∃ A∈As, inPoly A (rational x)

theorem union_correct (f : Objective 3) (As : List (HPoly 3)) (hs : ∀ A∈As,rank A≤2) :
    Correct (evaluate f) (Covered As) (unionSolve f As) := by
  induction As with
  | nil => simp [Covered,unionSolve,Correct]
  | cons A As ih =>
    convert merge_correct (solveSlice_correct f A (hs A List.mem_cons_self))
      (ih (fun B hb => hs B (List.mem_cons_of_mem _ hb))) using 2
    simp [Covered,List.mem_cons,or_and_right,exists_or]

def faces {n : ℕ} (v : Point n) : List (HPoly n) :=
  ((List.finRange n).filter (fun i => v i≠0)).map
    (fun i => slab (axis i) 0 (((v i).natAbs:ℚ)-1) (orthant n))

theorem faces_spec {n : ℕ} (v x : Point n) :
    Covered (faces v) x ↔ nonneg x ∧ ∃ i, x i < (v i).natAbs := by
  constructor
  · rintro ⟨A,ha,hx⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨_,hu⟩,hv⟩ := (slab_spec ..).1 hx
    rw [axis_eval] at hu
    change (x i:ℚ)≤((v i).natAbs:ℚ)-1 at hu
    have : x i≤((v i).natAbs:ℤ)-1 := by exact_mod_cast hu
    exact ⟨(orthant_spec _).1 hv,i,by omega⟩
  · rintro ⟨hx,i,hi⟩
    have hne : v i≠0 := by intro h; rw [h] at hi; simp at hi; exact (not_lt_of_ge (hx i)) hi
    refine ⟨_,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hne⟩,rfl⟩,?_⟩
    apply (slab_spec ..).2
    rw [axis_eval]
    refine ⟨⟨by change 0≤(x i:ℚ); exact_mod_cast hx i,?_⟩,(orthant_spec _).2 hx⟩
    change (x i:ℚ)≤((v i).natAbs:ℚ)-1
    exact_mod_cast (show x i≤((v i).natAbs:ℤ)-1 by omega)

theorem faces_rank (v : Point 3) (A) (ha : A∈faces v) : rank A≤2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  apply slab_rank
  intro he
  have := congrFun he i
  simp [axis] at this

end TernarySlices
