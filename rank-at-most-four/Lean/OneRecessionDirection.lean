import CubicPolyhedra
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Exact minimization for an H-polyhedron of recession dimension at most one
in arbitrary ambient dimension. The input consists only of rational coefficients.
All projection tests, cylinder bounds, lattice decompositions, and searches are
performed by the executable solver. -/
namespace OneRecessionDirection

open RationalProjection CubicPolyhedra IntegerLineOptimizer
def axis {n : ℕ} (k : Fin n) : Fin n → ℚ := fun i => if i=k then 1 else 0

theorem axis_eval {n : ℕ} (k : Fin n) (x : Fin n → ℚ) : dot (axis k) x=x k := by
  simp [dot,axis,ite_mul]

def mark (b : Bool) : ℚ := if b then 1 else -1

def choices (n : ℕ) : List (Fin n × Bool) :=
  (List.finRange n).flatMap fun k => [(k,true),(k,false)]

theorem choice_mem {n : ℕ} (k : Fin n) (b : Bool) : (k,b) ∈ choices n := by
  apply List.mem_flatMap.mpr
  exact ⟨k,List.mem_finRange _,by cases b <;> simp⟩

def direction {n : ℕ} (A : List (Inequality n)) :
    List (Fin n × Bool) → Option (Fin n × (Fin n → ℚ))
  | [] => none
  | (k,b)::xs =>
    match witness (graph (homogeneous A) (axis k)) (mark b) with
    | some d => some (k,d)
    | none => direction A xs

theorem direction_spec {n : ℕ} (A : List (Inequality n)) (xs : List (Fin n × Bool)) :
    match direction A xs with
    | some (k,d) => inRec A d ∧ d k≠0
    | none => ∀ k b, (k,b)∈xs → ¬∃ d, inRec A d ∧ d k=mark b := by
  induction xs with
  | nil => simp [direction]
  | cons v xs ih =>
    obtain ⟨k,b⟩ := v
    have hw := witness_spec (graph (homogeneous A) (axis k)) (mark b)
    cases he : witness (graph (homogeneous A) (axis k)) (mark b) with
    | some d =>
      simp only [he] at hw
      rw [graph_spec,homogeneous_spec,axis_eval] at hw
      simp only [direction,he]
      exact ⟨hw.1,by rw [hw.2]; cases b <;> norm_num [mark]⟩
    | none =>
      rw [he] at hw
      simp only [graph_spec,homogeneous_spec,axis_eval] at hw
      simp only [direction,he]
      cases htail : direction A xs with
      | some p => simpa only [htail] using ih
      | none =>
        rw [htail] at ih
        intro i e hm
        rcases List.mem_cons.mp hm with h | h
        · cases h; exact hw
        · exact ih i e h

theorem zero_rec_of_none {n : ℕ} (A : List (Inequality n))
    (hn : direction A (choices n)=none) {d : Fin n → ℚ} (hd : inRec A d) (k : Fin n) : d k=0 := by
  have hh := direction_spec A (choices n)
  rw [hn] at hh
  by_contra hz
  let q : ℚ := |d k|⁻¹
  have hq : 0 ≤ q := inv_nonneg.mpr (abs_nonneg _)
  have hrec : inRec A (fun i => d i*q) := by
    intro r hr
    change (∑ i, r.coeff i*(d i*q))≤0
    simp only [← mul_assoc,← Finset.sum_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (hd r hr) hq
  rcases lt_or_gt_of_ne hz with h | h
  · apply hh k false (choice_mem ..)
    exact ⟨_,hrec,by simp [mark,q,abs_of_neg h,hz]⟩
  · apply hh k true (choice_mem ..)
    exact ⟨_,hrec,by simp [mark,q,abs_of_pos h,hz]⟩

def realRecession {n : ℕ} (A : List (Inequality n)) : Set (Fin n → ℝ) :=
  {z | ∀ r ∈ A, ∑ i, (r.coeff i : ℝ)*z i ≤ 0}

noncomputable def rank {n : ℕ} (A : List (Inequality n)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (realRecession A))

theorem rec_minor {n : ℕ} (A : List (Inequality n)) (hr : rank A≤1)
    {d w : Fin n → ℚ} (hd : inRec A d) (hw : inRec A w) (i k : Fin n) :
    d k*w i-d i*w k=0 := by
  let S := Submodule.span ℝ (realRecession A)
  have lift (z : Fin n → ℚ) (hz : inRec A z) : (fun i => (z i : ℝ))∈S := by
    apply Submodule.subset_span
    intro r ha
    have h := hz r ha
    unfold dot at h
    have h' : ((∑ i, r.coeff i*z i : ℚ) : ℝ)≤0 := by exact_mod_cast h
    push_cast at h'
    exact h'
  let d' : S := ⟨_,lift d hd⟩
  let w' : S := ⟨_,lift w hw⟩
  obtain ⟨v,hv⟩ := (finrank_le_one_iff (K := ℝ) (V := S)).mp hr
  obtain ⟨a,ha⟩ := hv d'
  obtain ⟨b,hb⟩ := hv w'
  have eqd (j) : a * v.val j=(d j : ℝ) := congrArg (fun y : S => y.val j) ha
  have eqw (j) : b * v.val j=(w j : ℝ) := congrArg (fun y : S => y.val j) hb
  have h : (d k : ℝ)*(w i : ℝ)-(d i : ℝ)*(w k : ℝ)=0 := by rw [← eqd,← eqd,← eqw,← eqw]; ring
  exact_mod_cast h

def denominator {n : ℕ} (d : Fin n → ℚ) : ℕ := ∏ i, (d i).den
def integral {n : ℕ} (d : Fin n → ℚ) : Point n := fun i =>
  (d i).num * (∏ j ∈ Finset.univ.erase i, (d j).den : ℕ)

theorem integral_eq {n : ℕ} (d : Fin n → ℚ) (i : Fin n) :
    ((integral d i : ℤ) : ℚ) = d i*(denominator d : ℚ) := by
  have hnum : ((d i).num : ℚ)=d i*((d i).den : ℚ) :=
    (div_eq_iff (by exact_mod_cast (d i).den_nz)).mp (d i).num_div_den
  have hprod := Finset.mul_prod_erase Finset.univ (fun j => (d j).den) (Finset.mem_univ i)
  simp only [integral,Int.cast_mul,Int.cast_natCast,hnum,denominator,← hprod,Nat.cast_mul,mul_assoc]

theorem integral_ne {n : ℕ} {d : Fin n → ℚ} {k : Fin n} (hk : d k≠0) : integral d k≠0 := by
  have hpos : 0<denominator d := Finset.prod_pos (fun i _ => (d i).den_pos)
  intro hz
  have h := integral_eq d k
  rw [hz,Int.cast_zero] at h
  exact (mul_ne_zero hk (by exact_mod_cast hpos.ne')) h.symm

def crossForm {n : ℕ} (v : Point n) (k i : Fin n) : Fin n → ℚ :=
  fun j => v k * axis i j - v i * axis k j

theorem cross_eval {n : ℕ} (v : Point n) (k i : Fin n) (x : Fin n → ℚ) :
    dot (crossForm v k i) x = v k*x i - v i*x k := by
  have h (j : Fin n) (s : ℚ) : (∑ l, s*axis j l*x l)=s*x j := by
    simp only [mul_assoc,← Finset.mul_sum]
    exact congrArg (s*·) (axis_eval j x)
  simp only [dot,crossForm,sub_mul,Finset.sum_sub_distrib,h]

def radius {n : ℕ} (A : List (Inequality n)) (v : Point n) (k : Fin n) : ℕ :=
  ∑ i, (⌈width A (crossForm v k i)⌉₊ + (v i).natAbs*(v k).natAbs)

def flatRadius {n : ℕ} (A : List (Inequality n)) : ℕ := ∑ i, ⌈width A (axis i)⌉₊

theorem summand_le {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : f i≤∑ j, f j :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem flat_cover {n : ℕ} (A : List (Inequality n)) (h : direction A (choices n)=none)
    (x : Point n) (hx : inPoly A (rational x)) :
    ∃ a : Point n, (∀ i, |a i| ≤ (flatRadius A : ℤ)) ∧ ∃ t, line a 0 t=x := by
  refine ⟨x,fun i => ?_,0,by ext j; simp [line]⟩
  have ht := width_spec A (axis i) (fun d hd => (axis_eval ..).trans (zero_rec_of_none A h hd i)) hx
  rw [axis_eval] at ht
  have hceil := ht.trans (Nat.le_ceil _)
  simp only [rational] at hceil
  have hz : |x i|≤ (⌈width A (axis i)⌉₊ : ℤ) := by exact_mod_cast hceil
  exact hz.trans (by exact_mod_cast summand_le (fun j => ⌈width A (axis j)⌉₊) i)

theorem cover_of_transverse {n : ℕ} (A : List (Inequality n))
    (v : Point n) (k : Fin n) (hvk : v k≠0)
    (hzero : ∀ i w, inRec A w → dot (crossForm v k i) w=0)
    (x : Point n) (hx : inPoly A (rational x)) :
    ∃ a : Point n, (∀ i, |a i| ≤ (radius A v k : ℤ)) ∧ ∃ t, line a v t=x := by
  let t := x k / v k
  let a : Point n := fun i => x i-t*v i
  have he : x k%v k + t*v k=x k := Int.emod_add_ediv' _ _
  have habs : |x k%v k| ≤ (v k).natAbs := by
    rw [abs_of_nonneg (Int.emod_nonneg _ hvk)]
    exact (Int.emod_lt _ hvk).le
  refine ⟨a,fun i => ?_,t,by ext i; simp [line,a]⟩
  let c := crossForm v k i
  have h := (width_spec A c (hzero i) hx).trans (Nat.le_ceil _)
  rw [cross_eval] at h
  simp only [rational] at h
  have hb : |v k*x i-v i*x k|≤ (⌈width A c⌉₊ : ℤ) := by exact_mod_cast h
  have ha : v k*a i = (v k*x i-v i*x k)+v i*(x k%v k) := by
    change v k*(x i-t*v i)=_
    linear_combination -v i*he
  have hh := abs_add_le (v k*x i-v i*x k) (v i*(x k%v k))
  rw [← ha,abs_mul,abs_mul] at hh
  have hl : |a i| ≤ |v k| * |a i| := by
    have ho : (1 : ℤ)≤|v k| := by have := abs_pos.mpr hvk; omega
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ho (abs_nonneg (a i))
  have hmul := mul_le_mul_of_nonneg_left habs (abs_nonneg (v i))
  have hu : |a i| ≤ (⌈width A c⌉₊ : ℤ) + (v i).natAbs*(v k).natAbs := by
    have hi : |v i|=((v i).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    rw [hi] at hh hmul
    exact hl.trans (hh.trans (add_le_add hb hmul))
  exact hu.trans (by exact_mod_cast (summand_le
    (fun j => ⌈width A (crossForm v k j)⌉₊+(v j).natAbs*(v k).natAbs) i))

theorem rank_one_transverse {n : ℕ} (A : List (Inequality n)) (hr : rank A≤1)
    {d : Fin n → ℚ} (hd : inRec A d) (k i : Fin n) (w : Fin n → ℚ) (hw : inRec A w) :
    dot (crossForm (integral d) k i) w=0 := by
  rw [cross_eval,integral_eq,integral_eq]
  linear_combination (denominator d : ℚ)*rec_minor A hr hd hw i k


def solve {n : ℕ} (f : Objective n) (A : List (Inequality n)) : Answer (Point n) :=
  match direction A (choices n) with
  | none => solveBoxLines f A 0 (flatRadius A)
  | some (k,d) => solveBoxLines f A (integral d) (radius A (integral d) k)

/-- No oracle, supplied ray, vertex list, polyhedral cover or height bound occurs
in this algorithm. Its only mathematical hypothesis is the rank bound. -/
theorem solve_correct {n : ℕ} (f : Objective n) (A : List (Inequality n)) (hr : rank A≤1) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve f A) := by
  have h := direction_spec A (choices n)
  cases he : direction A (choices n) with
  | none => exact (by simpa only [solve,he] using solveBoxLines_correct f A 0 (flatRadius A) (flat_cover A he))
  | some p =>
    obtain ⟨k,d⟩ := p
    rw [he] at h
    simpa only [solve,he] using solveBoxLines_correct f A (integral d) (radius A (integral d) k)
      (cover_of_transverse A _ k (integral_ne h.2) (rank_one_transverse A hr h.1 k))

def zeroOnCone {n : ℕ} (A : List (Inequality n)) (u : Fin n → ℚ) : Bool :=
  (witness (graph (homogeneous A) u) 1).isNone &&
  (witness (graph (homogeneous A) u) (-1)).isNone

theorem normalized_absent {n : ℕ} (A : List (Inequality n)) (u : Fin n → ℚ) (t : ℚ) :
    (witness (graph (homogeneous A) u) t).isNone=true ↔ ¬∃ w, inRec A w ∧ dot u w=t := by
  have hs := witness_spec (graph (homogeneous A) u) t
  cases hw : witness (graph (homogeneous A) u) t with
  | none => simpa only [hw,graph_spec,homogeneous_spec,Option.isNone_none,true_iff] using hs
  | some w =>
    simp only [hw,graph_spec,homogeneous_spec] at hs
    simp only [Option.isNone_some,Bool.false_eq_true,false_iff,not_not]
    exact ⟨w,hs⟩

theorem zeroOnCone_spec {n : ℕ} (A : List (Inequality n)) (u : Fin n → ℚ) :
    zeroOnCone A u=true ↔ ∀ w, inRec A w → dot u w=0 := by
  simp only [zeroOnCone,Bool.and_eq_true,normalized_absent]
  constructor
  · rintro ⟨h₁,h₂⟩ w hw
    by_contra hn
    let t := dot u w
    have scaled (v : Fin n → ℚ) : dot v (fun i => w i*|t|⁻¹) = dot v w*|t|⁻¹ := by
      simp only [dot,Finset.sum_mul,mul_assoc]
    have hr : inRec A (fun i => w i*|t|⁻¹) := fun r h =>
      (scaled r.coeff).le.trans (mul_nonpos_of_nonpos_of_nonneg (hw r h) (inv_nonneg.mpr (abs_nonneg _)))
    change t≠0 at hn
    rcases lt_or_gt_of_ne hn with h | h
    · apply h₂; refine ⟨_,hr,?_⟩
      rw [scaled]; change t*|t|⁻¹ = -1; simp [abs_of_neg h,hn]
    · apply h₁; refine ⟨_,hr,?_⟩
      rw [scaled]; change t*|t|⁻¹ = 1; simp [abs_of_pos h,hn]
  · intro h
    constructor <;> rintro ⟨w,hw,he⟩ <;> rw [h w hw] at he <;> norm_num at he

/-- On inputs of unrestricted rank a failure to certify the transverse bounds
is represented by the outer none. A present answer has its ordinary meaning. -/
def checkedSolve {n : ℕ} (f : Objective n) (A : List (Inequality n)) : Option (Answer (Point n)) :=
  match direction A (choices n) with
  | none => some (solveBoxLines f A 0 (flatRadius A))
  | some (k,d) =>
    if (List.finRange n).all (fun i => zeroOnCone A (crossForm (integral d) k i)) then
      some (solveBoxLines f A (integral d) (radius A (integral d) k))
    else none

theorem checkedSolve_sound {n : ℕ} (f : Objective n) (A : List (Inequality n)) {r}
    (hs : checkedSolve f A=some r) : Correct (evaluate f) (fun x => inPoly A (rational x)) r := by
  have h := direction_spec A (choices n)
  cases hd : direction A (choices n) with
  | none =>
    simp only [checkedSolve,hd,Option.some.injEq] at hs
    rw [← hs]; exact solveBoxLines_correct _ _ _ _ (flat_cover A hd)
  | some p =>
    obtain ⟨k,d⟩ := p
    simp only [hd] at h
    simp only [checkedSolve,hd] at hs
    split at hs <;> rename_i htest
    · cases hs
      apply solveBoxLines_correct
      apply cover_of_transverse _ _ _ (integral_ne h.2)
      intro i
      exact (zeroOnCone_spec ..).1 ((List.all_eq_true.mp htest) i (List.mem_finRange i))
    · contradiction

theorem checkedSolve_complete {n : ℕ} (f : Objective n) (A : List (Inequality n)) (hr : rank A≤1) :
    checkedSolve f A = some (solve f A) := by
  have h := direction_spec A (choices n)
  cases hd : direction A (choices n) with
  | none => simp [checkedSolve,solve,hd]
  | some p =>
    obtain ⟨k,d⟩ := p
    simp only [hd] at h
    have htest (i : Fin n) : zeroOnCone A (crossForm (integral d) k i)=true :=
      (zeroOnCone_spec ..).2 (rank_one_transverse A hr h.1 k i)
    simp [checkedSolve,solve,hd,htest]

def strictlyPositive {n : ℕ} (f : Objective n) (A : List (Inequality n)) : Bool :=
  match solve f A with
  | .empty => true
  | .unbounded => false
  | .minimum x => decide (0<evaluate f x)

theorem strictlyPositive_correct {n : ℕ} (f : Objective n) (A : List (Inequality n)) (hr : rank A≤1) :
    strictlyPositive f A=true ↔ ∀ x : Point n, inPoly A (rational x) → 0<evaluate f x := by
  have h := solve_correct f A hr
  cases he : solve f A with
  | empty =>
    rw [he] at h
    exact ⟨fun _ x hx => False.elim (h x hx),fun _ => by simp [strictlyPositive,he]⟩
  | unbounded =>
    rw [he] at h
    obtain ⟨x,hx,hn⟩ := h 0
    simp only [strictlyPositive,he,Bool.false_eq_true,false_iff]
    exact fun hall => (not_lt_of_ge hn.le) (hall x hx)
  | minimum x =>
    rw [he] at h
    simp only [strictlyPositive,he,decide_eq_true_eq]
    exact ⟨fun hp y hy => hp.trans_le (h.2 y hy),fun all => all _ h.1⟩

end OneRecessionDirection
