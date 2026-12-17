import TernaryMixedFibers
import TernaryQuadratic
import RankThreeMinimum
import CertifiedCellOptimizer
import TernaryCoerciveCells
import NegativeQuadraticRay
import Mathlib.Analysis.Calculus.Deriv.Slope
import CubicPolyhedra
import Mathlib
import CubicCertificateChain
import CubicDenseCertificates
import IntegralUnitPeriod
import Mathlib.Dynamics.PeriodicPts.Lemmas
import CubicCertificateBounds
import Mathlib.Algebra.Module.ZLattice.Basic
import CubicTranslationHeight
import Lean.Util.CollectAxioms

/-! Dimension-independent form of the rational-radical and chord reductions.
The lower solver is called only on the displayed slabs. -/
namespace CubicFiberReduction
open CubicPolyhedra RationalProjection IntegerLineOptimizer TernarySlices CubicDifferences
open OneRecessionDirection TernaryLineDescent

variable {n : ℕ}
abbrev Lower (n : ℕ) := Objective n → HPoly n → Answer (Point n)
def Good (run : Lower n) (f : Objective n) :=
  ∀ A, rank A < n → Correct (evaluate f) (fun x => inPoly A (rational x)) (run f A)

theorem slab_drop (a : Fin n → ℚ) (ha : a≠0) (l u : ℚ) (A : HPoly n) :
    rank (slab a l u A) < n := by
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
    let v : Fin n → ℝ := fun j => if j=i then 1 else 0
    have hm : v∈LinearMap.ker L := he ▸ Submodule.mem_top
    change (∑ j, (a j:ℝ)*v j)=0 at hm
    simpa [v,mul_ite] using hm
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hk)
  have hdim : Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) = n := by simp
  unfold rank
  have hs' := Submodule.finrank_mono hs
  omega

theorem faces_drop (v : Point n) (A) (ha : A∈faces v) : rank A<n := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  apply slab_drop
  intro he
  have := congrFun he i
  simp [axis] at this

def onUnion (run : Lower n) (f : Objective n) : List (HPoly n) → Answer (Point n)
  | [] => .empty
  | A::As => merge (evaluate f) (run f A) (onUnion run f As)

theorem onUnion_correct (run : Lower n) (f : Objective n) (hr : Good run f) (As : List (HPoly n)) (hs : ∀ A∈As,rank A<n) :
    Correct (evaluate f) (Covered As) (onUnion run f As) := by
  induction As with
  | nil => simp [Covered,onUnion,Correct]
  | cons A As ih =>
    convert merge_correct (hr A (hs A List.mem_cons_self))
      (ih (fun B hb => hs B (List.mem_cons_of_mem _ hb))) using 2
    simp [Covered,List.mem_cons,or_and_right,exists_or]

def linearRay (run : Lower n) (f : Objective n) (v : Point n) : Answer (Point n) :=
  let g := delta f v
  let slices := faces v
  if negative g (onUnion run g slices) then .unbounded else onUnion run f slices

theorem linearRay_correct (run : Lower n) (f : Objective n) {v : Point n} (hf : Good run f) (hg₀ : Good run (delta f v)) (hv : v≠0) (hn : nonneg v)
    (hinv : ∀ x, evaluate (delta f v) (x+v)=evaluate (delta f v) x) :
    Correct (evaluate f) nonneg (linearRay run f v) := by
  let g := delta f v
  have rayg (y) (k : ℕ) : evaluate g (line y v k)=evaluate g y := by
    induction k with
    | zero => simp [line]
    | succ k ih => rw [ray_succ,hinv]; exact ih
  have rayf (y) (k : ℕ) : evaluate f (line y v k)=evaluate f y+(k:ℚ)*evaluate g y := by
    induction k with
    | zero => simp [line]
    | succ k ih =>
      have he := delta_eval f v (line y v k)
      change evaluate g (line y v k)=_ at he
      rw [rayg,← ray_succ,ih] at he
      simp only [Nat.cast_succ] at he ⊢; linarith
  have hg := negative_spec g _ _ (onUnion_correct run g hg₀ (faces v) (faces_drop v))
  change Correct _ _ (if negative g (onUnion run g (faces v)) then _ else _)
  split <;> rename_i h
  · obtain ⟨y,hy,hs⟩ := hg.mp h
    intro B
    obtain ⟨k,hk⟩ := exists_nat_gt ((evaluate f y-B)/(-evaluate g y))
    have ht := (div_lt_iff₀ (neg_pos.mpr hs)).mp hk
    exact ⟨_,ray_nonneg ((faces_spec ..).1 hy).1 hn k,by rw [rayf]; linarith⟩
  · apply BinaryQuadraticMinimum.dominated (onUnion_correct run f hf _ (faces_drop v))
      (fun y hy => ((faces_spec ..).1 hy).1)
    intro x hx
    obtain ⟨y,hy,m,rfl⟩ := split hv hn hx
    have hpos : 0≤evaluate g y := le_of_not_gt (fun hbad => h (hg.mpr ⟨y,hy,hbad⟩))
    exact ⟨y,hy,by rw [rayf]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hpos)⟩

def quadraticRay (run : Lower n) (f : Objective n) (v : Point n) (a : Fin n → ℚ) (b : ℚ) : Answer (Point n) :=
  let c := dot a (rational v)
  if c<0 then .unbounded
  else if c=0 then linearRay run f v
  else onUnion run f (slab a (-b) (c-b) (orthant n) :: faces v)

set_option maxHeartbeats 1000000 in
theorem quadraticRay_correct (run : Lower n) (f : Objective n) {v : Point n} (hf : Good run f) (hg₀ : Good run (delta f v)) (hv : v≠0) (hn : nonneg v)
    (a : Fin n → ℚ) (b : ℚ) (h : ∀ x, evaluate (delta f v) x=b+dot a (rational x)) :
    Correct (evaluate f) nonneg (quadraticRay run f v a b) := by
  let c := dot a (rational v)
  have step (y) (k : ℕ) : evaluate f (line y v (k+1:ℕ))-evaluate f (line y v k)=
      (b+dot a (rational y))+(k:ℚ)*c := by
    rw [ray_succ,← delta_eval,h,ray_dot]; ring
  by_cases hc : c<0
  · simp only [quadraticRay,show dot a (rational v)=c from rfl,if_pos hc,Correct]
    intro B
    obtain ⟨k,hk⟩ := sequence_down (fun k : ℕ => evaluate f (line 0 v k)) c _ hc (step 0) B
    exact ⟨_,ray_nonneg (y:=0) (fun i => le_rfl) hn k,hk⟩
  by_cases hz : c=0
  · have ha : ∀ x, evaluate (delta f v) (x+v)=evaluate (delta f v) x := by
      intro x; rw [h,h]
      have ht := ray_dot a x v 1
      rw [show dot a (rational v)=c from rfl,hz] at ht
      simpa only [Nat.cast_one,line_one,mul_zero,add_zero] using congrArg (b+·) ht
    simpa only [quadraticRay,show dot a (rational v)=c from rfl,if_neg hc,if_pos hz] using linearRay_correct run f hf hg₀ hv hn ha
  have hp : 0<c := lt_of_le_of_ne (le_of_not_gt hc) (Ne.symm hz)
  have hne : a≠0 := by rintro rfl; simp [c,dot] at hz
  let S := slab a (-b) (c-b) (orthant n)
  have hS : OneRecessionDirection.rank S<n := slab_drop a hne _ _ _ 
  have hs : ∀ A∈S::faces v,OneRecessionDirection.rank A<n := by
    intro A hA; rcases List.mem_cons.mp hA with rfl|hm
    · exact hS
    · exact faces_drop v A hm
  simp only [quadraticRay,show dot a (rational v)=c from rfl,if_neg hc,if_neg hz]
  apply BinaryQuadraticMinimum.dominated (onUnion_correct run f hf (S::faces v) hs)
  · rintro x ⟨A,hm,hx⟩
    rcases List.mem_cons.mp hm with rfl|hh
    · exact (orthant_spec _).1 ((slab_spec ..).1 hx).2
    · exact ((faces_spec ..).1 ⟨_,hh,hx⟩).1
  · intro x hx
    obtain ⟨y,hy,m,rfl⟩ := split hv hn hx
    obtain ⟨k,hmin,he⟩ := sequence_min (fun k : ℕ => evaluate f (line y v k)) c _ hp (step y)
    refine ⟨_,?_,hmin m⟩
    rcases he with rfl|he
    · obtain ⟨A,ha,hh⟩ := hy
      exact ⟨A,List.mem_cons_of_mem _ ha,by simpa [line] using hh⟩
    · refine ⟨S,List.mem_cons_self,(slab_spec ..).2 ⟨?_,(orthant_spec _).2 (ray_nonneg ((faces_spec ..).1 hy).1 hn k)⟩⟩
      rw [ray_dot]; constructor <;> linarith

def twoSigns (v : Point n) := (∃ i,0<v i) ∧ (∃ i,v i<0)

theorem fiber_bound {x v : Point n} (hv : twoSigns v) (t : ℤ) (ht : nonneg (line x v t)) :
    -(QuadraticEndpointDescent.radius x:ℤ) ≤ t ∧ t ≤ QuadraticEndpointDescent.radius x := by
  by_cases hp : 0 ≤ t
  · have h : nonneg (line x v (t.toNat:ℤ)) := by simpa [Int.toNat_of_nonneg hp] using ht
    have hb := QuadraticEndpointDescent.step_bound hv.2 h
    omega
  · have he : line x (-v) ((-t).toNat:ℤ)=line x v t := by
      funext i; simp [line,Int.toNat_of_nonneg (show 0 ≤ -t by omega)]
    have hv' : ∃ i,(-v) i<0 := by simpa using hv.1
    have hb := QuadraticEndpointDescent.step_bound hv' (he ▸ ht)
    omega

theorem fiber_min (f : Objective n) {x v : Point n} (hx : nonneg x) (hv : twoSigns v) :
    ∃ t : ℤ,nonneg (line x v t) ∧ evaluate f (line x v t) ≤ evaluate f x ∧
      (∀ u,nonneg (line x v u) → evaluate f (line x v t) ≤ evaluate f (line x v u)) ∧
      (∀ u,u<t → nonneg (line x v u) → evaluate f (line x v t)<evaluate f (line x v u)) := by
  classical
  let R : ℤ := QuadraticEndpointDescent.radius x
  let S := (Finset.Icc (-R) R).filter (fun u => nonneg (line x v u))
  have hs (t) : t∈S ↔ nonneg (line x v t) := by
    simp only [S,Finset.mem_filter,Finset.mem_Icc]
    exact ⟨And.right,fun h => ⟨fiber_bound hv _ h,h⟩⟩
  have hzero : 0∈S := (hs _).2 (by simpa using hx)
  let F (t : ℤ) := evaluate f (line x v t)
  obtain ⟨g,hg,hmin⟩ := S.exists_min_image F ⟨0,hzero⟩
  let T := S.filter (fun u => F u=F g)
  have hT : T.Nonempty := ⟨g,Finset.mem_filter.mpr ⟨hg,rfl⟩⟩
  let t := T.min' hT
  have ht := Finset.mem_filter.mp (T.min'_mem hT)
  have hall (u) (hu : nonneg (line x v u)) : F t ≤ F u := ht.2 ▸ hmin u ((hs u).2 hu)
  refine ⟨t,(hs _).1 ht.1,by simpa [F] using (ht.2 ▸ hmin 0 hzero : F t ≤ F 0),hall,?_⟩
  intro u hu hfeas
  apply lt_of_le_of_ne (hall u hfeas)
  intro he
  have hmem : u∈T := Finset.mem_filter.mpr ⟨(hs _).2 hfeas,he.symm.trans ht.2⟩
  exact (not_lt_of_ge (T.min'_le u hmem)) hu

theorem neighbors {y v : Point n} (hy : nonneg y) (h : ¬Covered (faces v) y) :
    nonneg (y-v) ∧ nonneg (y+v) := by
  have hb (i) : |v i| ≤ y i := by
    by_contra! hh; exact h ((faces_spec ..).2 ⟨hy,i,by simpa only [Int.natCast_natAbs] using hh⟩)
  constructor <;> intro i
  · exact sub_nonneg.mpr ((le_abs_self _).trans (hb i))
  · have := (neg_le_abs (v i)).trans (hb i)
    change 0 ≤ y i+v i; omega

theorem inner_or_face (f : Objective n) {x v : Point n} (hx : nonneg x) (hv : twoSigns v) :
    ∃ y,nonneg y ∧ evaluate f y ≤ evaluate f x ∧
      (Covered (faces v) y ∨ (0 ≤ evaluate (delta f v) y ∧ evaluate (delta f v) (y-v)<0)) := by
  obtain ⟨t,hy,hle,hmin,hstrict⟩ := fiber_min f hx hv
  let y := line x v t
  refine ⟨y,hy,hle,?_⟩
  by_cases h : Covered (faces v) y
  · exact Or.inl h
  have nb := neighbors hy h
  have hplus : line x v (t+1)=y+v := by ext i; simp [y,line]; ring
  have hminus : line x v (t-1)=y-v := by ext i; simp [y,line]; ring
  have hu := hmin (t+1) (hplus ▸ nb.2)
  have hd := hstrict (t-1) (by omega) (hminus ▸ nb.1)
  change evaluate f y ≤ _ at hu
  change evaluate f y < _ at hd
  rw [hplus] at hu
  rw [hminus] at hd
  exact Or.inr ⟨by rw [delta_eval]; linarith,by rw [delta_eval,sub_add_cancel]; linarith⟩

theorem concaveChord_correct (run : Lower n) (f : Objective n) {v : Point n} (hf : Good run f) (hv : twoSigns v)
    (hconc : ∀ x,evaluate (delta (delta f v) v) x ≤ 0) :
    Correct (evaluate f) nonneg (onUnion run f (faces v)) := by
  apply BinaryQuadraticMinimum.dominated (onUnion_correct run f hf _ (faces_drop _)) (fun x hx => ((faces_spec ..).1 hx).1)
  intro x hx
  obtain ⟨y,_,hy,hb|⟨h₁,h₂⟩⟩ := inner_or_face f hx hv
  · exact ⟨y,hb,hy⟩
  · have he := hconc (y-v)
    rw [delta_eval,sub_add_cancel] at he
    linarith

def quadraticChord (run : Lower n) (f : Objective n) (v : Point n) (a : Fin n → ℚ) (b : ℚ) : Answer (Point n) :=
  let c := dot a (rational v)
  if c ≤ 0 then onUnion run f (faces v)
  else onUnion run f (slab a (-b) (c-b) (orthant n)::faces v)

set_option maxHeartbeats 1200000 in
theorem quadraticChord_correct (run : Lower n) (f : Objective n) {v : Point n} (hf : Good run f) (hv : twoSigns v) (a : Fin n → ℚ) (b : ℚ)
    (h : ∀ x,evaluate (delta f v) x=b+dot a (rational x)) :
    Correct (evaluate f) nonneg (quadraticChord run f v a b) := by
  let c := dot a (rational v)
  have rule (x : Point n) : evaluate (delta (delta f v) v) x=c := by
    rw [delta_eval,h,h]
    simp [c,dot,rational,mul_add,Finset.sum_add_distrib]
  by_cases hc : c ≤ 0
  · simpa only [quadraticChord,show dot a (rational v)=c from rfl,if_pos hc] using
      concaveChord_correct run f hf hv (fun x => (rule x).le.trans hc)
  have ha : a≠0 := by rintro rfl; simp [c,dot] at hc
  let S := slab a (-b) (c-b) (orthant n)
  have hr : ∀ A∈S::faces v,OneRecessionDirection.rank A<n := by
    intro A hA
    rcases List.mem_cons.mp hA with rfl|hh
    · exact slab_drop a ha _ _ _
    · exact faces_drop v A hh
  simp only [quadraticChord,show dot a (rational v)=c from rfl,if_neg hc]
  apply BinaryQuadraticMinimum.dominated (onUnion_correct run f hf _ hr)
  · rintro x ⟨A,hA,hx⟩
    rcases List.mem_cons.mp hA with rfl|hh
    · exact (orthant_spec _).1 ((slab_spec ..).1 hx).2
    · exact ((faces_spec ..).1 ⟨_,hh,hx⟩).1
  · intro x hx
    obtain ⟨y,hpos,hy,hb|⟨h₁,h₂⟩⟩ := inner_or_face f hx hv
    · obtain ⟨A,ha,hh⟩ := hb; exact ⟨y,⟨_,List.mem_cons_of_mem _ ha,hh⟩,hy⟩
    · have he := rule (y-v)
      rw [delta_eval,sub_add_cancel] at he
      rw [h y] at he h₁
      exact ⟨y,⟨S,List.mem_cons_self,(slab_spec ..).2 ⟨⟨by linarith,by linarith⟩,(orthant_spec y).2 hpos⟩⟩,hy⟩

end CubicFiberReduction

/-! Recover the rational radical of the leading cubic by linear feasibility.
All entries are computed from the original sparse coefficients. -/
namespace CubicRadicalKernel
open CubicPolyhedra CubicOrthantReduction CubicDifferences RationalProjection
open OneRecessionDirection TernarySlices TernaryQuadratic

variable {n : ℕ}

def row (f : Objective n) (i j : Fin n) : Fin n → ℚ :=
  (jet (delta f (axisZ i)) (axisZ j)).a

def InKernel (f : Objective n) (v : Fin n → ℚ) :=
  ∀ i j, dot (row f i j) v = 0

def matrixCone (f : Objective n) : HPoly n :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    [⟨row f i j,0⟩, ⟨- row f i j,0⟩]

theorem cone_spec (f : Objective n) (v : Fin n → ℚ) :
    inRec (matrixCone f) v ↔ InKernel f v := by
  simp only [inRec,matrixCone,List.mem_flatMap,List.mem_finRange,true_and,List.mem_cons,
    List.not_mem_nil,or_false,forall_exists_index,forall_eq_or_imp,forall_eq,neg_dot]
  constructor
  · intro h i j
    have hp := h ⟨row f i j,0⟩ i j (Or.inl rfl)
    have hm := h ⟨-row f i j,0⟩ i j (Or.inr rfl)
    change dot (row f i j) v ≤ 0 at hp
    change dot (-row f i j) v ≤ 0 at hm
    rw [neg_dot] at hm
    linarith
  · intro h r i j hr
    rcases hr with rfl|rfl
    · exact (h i j).le
    · change dot (-row f i j) v ≤ 0
      rw [neg_dot,h i j,neg_zero]

theorem dot_add_vec (a : Fin n → ℚ) (x y : Point n) :
    dot a (rational (x+y)) = dot a (rational x)+dot a (rational y) := by
  simp [dot,rational,mul_add,Finset.sum_add_distrib]

theorem dot_axis (a : Fin n → ℚ) (i : Fin n) :
    dot a (rational (axisZ i))=a i := by
  simp [dot,rational,axisZ,mul_ite]

theorem triple (f : Objective n) (i j : Fin n) (v x : Point n) :
    evaluate (delta (delta (delta f v) (axisZ i)) (axisZ j)) x =
      dot (row f i j) (rational v) := by
  have perm : evaluate (delta (delta (delta f v) (axisZ i)) (axisZ j)) x =
      evaluate (delta (delta (delta f (axisZ i)) (axisZ j)) v) x := by
    simp only [delta_eval,add_comm,add_left_comm,add_assoc]
    ring
  rw [perm,delta_eval,jet_value _ _ _ (delta_low f (axisZ i)),jet_value _ _ _ (delta_low f (axisZ i))]
  simp [Aff.val,dot_add_vec,row]

theorem kernel_of_affine (f : Objective n) (v : Point n) (p : Aff n)
    (h : ∀ x,evaluate (delta f v) x=p.val x) : InKernel f (rational v) := by
  intro i j
  rw [← triple f i j v 0]
  simp only [delta_eval] at h ⊢
  simp only [h,Aff.val,dot_add_vec]
  ring

/-- Translation invariance under all coordinate steps implies constancy on the whole lattice. -/
theorem constant_of_steps (F : Point n → ℚ) (h : ∀ x i,F (x+axisZ i)=F x) (y : Point n) :
    F y=F 0 := by
  let fixed (w : Point n) := ∀ x,F (x+w)=F x
  have zero : fixed 0 := by intro x; simp
  have add (v w) (hv : fixed v) (hw : fixed w) : fixed (v+w) := by
    intro x; rw [← add_assoc,hw,hv]
  have neg (v) (hv : fixed v) : fixed (-v) := by
    intro x; have H := hv (x-v); simpa [sub_eq_add_neg] using H.symm
  have each (i : Fin n) (m : ℤ) : fixed (Pi.single i m) := by
    have step : Pi.single i (1:ℤ)=axisZ i := by
      ext j; by_cases hj : j=i <;> simp [hj,axisZ,Pi.single_apply]
    have plus (k : ℕ) : fixed (Pi.single i (k:ℤ)) := by
      induction k with
      | zero => simpa using zero
      | succ k ih =>
        rw [Nat.cast_succ,Pi.single_add,step]
        exact add _ _ ih (fun x => h x i)
    cases m with
    | ofNat k => exact plus k
    | negSucc k =>
      have H := neg _ (plus (k+1))
      simpa only [← Pi.single_neg] using H
  have H := Pi.single_induction fixed y zero add each (0 : Point n)
  simpa using H

def affineData (f : Objective n) (v : Point n) : Aff n :=
  let g := delta f v
  ⟨fun i => (jet g (axisZ i)).b, evaluate g 0⟩

theorem affine_of_kernel (f : Objective n) (v : Point n) (hv : InKernel f (rational v)) (x : Point n) :
    evaluate (delta f v) x = (affineData f v).val x := by
  let g := delta f v
  have step (y : Point n) (i : Fin n) :
      evaluate g (y+axisZ i)-evaluate g y=(jet g (axisZ i)).b := by
    have ha (j : Fin n) : (jet g (axisZ i)).a j=0 := by
      have H := (triple f i j v 0).trans (hv i j)
      change evaluate (delta (delta g (axisZ i)) (axisZ j)) 0=0 at H
      rw [delta_eval,zero_add,jet_value _ _ _ (delta_low f v),jet_value _ _ _ (delta_low f v)] at H
      simpa [Aff.val,dot_axis,rational,dot,axisZ,mul_ite] using H
    rw [← delta_eval,jet_value _ _ _ (delta_low f v)]
    change (jet g (axisZ i)).val y=(jet g (axisZ i)).b
    simp only [Aff.val,dot,ha,zero_mul,Finset.sum_const_zero,add_zero]
  let p := affineData f v
  have H := constant_of_steps (fun y => evaluate g y-p.val y) (by
    intro y i
    have h := step y i
    change evaluate g (y+axisZ i)-(p.b+dot p.a (rational (y+axisZ i)))=
      evaluate g y-(p.b+dot p.a (rational y))
    rw [dot_add_vec,dot_axis]
    change _-(p.b+(_+(jet g (axisZ i)).b))=_; linarith) x
  change evaluate g x-p.val x=evaluate g 0-p.val 0 at H
  have hz : p.val 0=evaluate g 0 := by simp [p,affineData,Aff.val,dot,rational,g]
  rw [hz,sub_self,sub_eq_zero] at H
  exact H

def select (f : Objective n) : Option (Point n) := do
  let (k,d) ← direction (matrixCone f) (choices n)
  let v := integral d
  return if 0<v k then v else -v

theorem select_spec (f : Objective n) :
    match select f with
    | some v => (∃ i,0<v i) ∧ InKernel f (rational v)
    | none => ∀ d,InKernel f d → d=0 := by
  have hs := direction_spec (matrixCone f) (choices n)
  cases he : direction (matrixCone f) (choices n) with
  | none =>
    simp only [select,he,Option.bind_none,bind,Option.bind] 
    intro d hd; exact funext (zero_rec_of_none _ he ((cone_spec ..).2 hd))
  | some pair =>
    obtain ⟨k,d⟩ := pair
    rw [he] at hs
    have hk := (cone_spec ..).1 hs.1
    have hne := integral_ne hs.2
    have hi : InKernel f (rational (integral d)) := by
      intro i j
      change (∑ l,row f i j l*((integral d l:ℤ):ℚ))=0
      simp_rw [integral_eq,← mul_assoc]
      rw [← Finset.sum_mul,show (∑ l,row f i j l*d l)=0 from hk i j,zero_mul]
    simp only [select,he,Option.bind_some,bind,Option.bind,pure]
    split
    · exact ⟨⟨k,by assumption⟩,hi⟩
    · rename_i hn
      refine ⟨⟨k,by change 0 < -integral d k; omega⟩,?_⟩
      intro i j
      change (∑ l,row f i j l*((-(integral d l):ℤ):ℚ))=0
      simp only [Int.cast_neg,mul_neg,Finset.sum_neg_distrib]
      exact neg_eq_zero.mpr (hi i j)

end CubicRadicalKernel

/-! Stability of a bounded number of rational linear arguments under the
integer affine substitutions used by the monoid cover. -/
namespace CubicEssentialForms
open CubicPolyhedra CubicDifferences RationalProjection CubicOrthantReduction
open IntegerMonoidCover TernaryQuadratic QuadraticPullback CubicRadicalKernel

abbrev Space (n : ℕ) := Fin n → ℚ

/-- The residual function may be given abstractly. Only the sparse polynomial
is used by the algorithm. The quadratic summand may involve every variable. -/
def Factors (m : ℕ) {n : ℕ} (f : Objective n) : Prop :=
  ∃ (M : Space n →ₗ[ℚ] Space m) (G : Space m → ℚ) (q : Objective n),
    IsQuadratic q ∧ ∀ x,evaluate f x=G (M (rational x))+evaluate q x

theorem quadratic_factors (m : ℕ) {n : ℕ} (f : Objective n) (h : IsQuadratic f) : Factors m f :=
  ⟨0,fun _ => 0,f,h,fun _ => (zero_add _).symm⟩

def rayMap {n : ℕ} (c : Cell n) : Space c.rays.length →ₗ[ℚ] Space n where
  toFun z i := ∑ j,z j*((c.rays.get j) i:ℚ)
  map_add' x y := by ext i; simp [add_mul,Finset.sum_add_distrib]
  map_smul' t x := by ext i; simp [Finset.mul_sum,mul_assoc]

def image {n : ℕ} (c : Cell n) (z : Point c.rays.length) : Point n :=
  fun i => c.anchor i + ∑ j,z j*(c.rays.get j) i

theorem image_rat {n : ℕ} (c : Cell n) (z : Point c.rays.length) :
    rational (image c z)=rational c.anchor+rayMap c (rational z) := by
  ext i; simp [rayMap,image,rational]

theorem factor_sum_int {n : ℕ} (c : Cell n) (i : Fin n) (z : Point c.rays.length) :
    ((factors c i).map (fun t => t.1*factorValue z t.2)).sum = (image c z i:ℚ) := by
  simp only [image,factors,List.map_cons,List.map_map,Function.comp_def,List.sum_cons,factorValue,
    mul_one,Int.cast_add,Int.cast_sum,Int.cast_mul]
  congr 1
  rw [← List.sum_ofFn,← List.ofFn_eq_map]
  apply congrArg List.sum; apply congrArg List.ofFn; funext j; ring

theorem pullback_int {n : ℕ} (c : Cell n) (f : Objective n) (z : Point c.rays.length) :
    evaluate (pullback c f) z = evaluate f (image c z) := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨q,m⟩ := t
    change evaluate (expandTerm c q m++pullback c ts) z=q*m.eval (image c z)+evaluate ts (image c z)
    rw [eval_append,ih]; congr 1
    cases m with
    | constant => simp [expandTerm,evaluate,Monomial.eval]
    | linear i => rw [expandTerm,expand3_eval,factor_sum_int]; simp [unitFactor,factorValue,Monomial.eval]
    | quadratic i j =>
      rw [expandTerm,expand3_eval,factor_sum_int,factor_sum_int]
      simp [unitFactor,factorValue,Monomial.eval]; ring
    | cubic i j k => simp [expandTerm,expand3_eval,factor_sum_int,Monomial.eval]; ring

theorem factors_pullback {m n : ℕ} (c : Cell n) (f : Objective n) (hf : Factors m f) :
    Factors m (pullback c f) := by
  obtain ⟨M,G,q,hq,h⟩ := hf
  refine ⟨M.comp (rayMap c),fun u => G (M (rational c.anchor)+u),pullback c q,
    pullback_quadratic c q hq,?_⟩
  intro z
  rw [pullback_int,pullback_int,h,image_rat,map_add,LinearMap.comp_apply]

theorem select_exists {m n : ℕ} (f : Objective n) (hn : m<n) (hf : Factors m f) :
    ∃ v,select f=some v := by
  obtain ⟨M,G,q,hq,h⟩ := hf
  cases he : select f with
  | some v => exact ⟨v,rfl⟩
  | none =>
    have hz := select_spec f
    rw [he] at hz
    have hinj : Function.Injective M := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro d hd
      let v := OneRecessionDirection.integral d
      let D := OneRecessionDirection.denominator d
      have hD : (D:ℚ)≠0 := by
        have hpos : 0<D := Finset.prod_pos (fun i _ => (d i).den_pos)
        exact_mod_cast hpos.ne'
      have hv : rational v=(D:ℚ) • d := by
        ext i; exact (OneRecessionDirection.integral_eq d i).trans (mul_comm ..)
      have hMv : M (rational v)=0 := by rw [hv,map_smul,hd,smul_zero]
      have hAff (x : Point n) : evaluate (delta f v) x=(jet q v).val x := by
        have hadd : rational (x+v)=rational x+rational v := by ext i; simp [rational]
        rw [delta_eval,h,h,hadd,map_add,hMv,add_zero,add_sub_add_left_eq_sub]
        exact (delta_eval q v x).symm.trans (jet_value q v x hq)
      have H := hz _ (kernel_of_affine f v _ hAff)
      rw [hv] at H
      exact (smul_eq_zero.mp H).resolve_left hD
    have hd := LinearMap.finrank_le_finrank_of_injective hinj
    simp [Space] at hd
    omega

end CubicEssentialForms

namespace CubicAffineAxes
open CubicPolyhedra TernarySlices CubicDifferences IntegerLineOptimizer
open CubicFiberReduction

def axes (f : Objective n) : Option (Fin n) :=
  (List.finRange n).find? (fun i => zeroTest (delta (delta f (axisZ i)) (axisZ i)))

theorem axes_sound (f : Objective n) {i} (h : axes f=some i) :
    ∀ x,evaluate (delta f (axisZ i)) (x+axisZ i)=evaluate (delta f (axisZ i)) x := by
  have hh := List.find?_some h
  intro x; have hval := zero_eval hh x
  rw [delta_eval,sub_eq_zero] at hval
  exact hval

theorem axes_complete (f : Objective n) {i : Fin n}
    (hi : zeroTest (delta (delta f (axisZ i)) (axisZ i))=true) : ∃ j,axes f=some j := by
  cases h : axes f with
  | some j => exact ⟨_,rfl⟩
  | none =>
    have hh := List.find?_eq_none.mp h i (List.mem_finRange _)
    simp [hi] at hh

theorem axis_correct (run : Lower n) (f : Objective n) {i : Fin n} (h : axes f=some i)
    (hf : Good run f) (hg : Good run (delta f (axisZ i))) :
    Correct (evaluate f) nonneg (linearRay run f (axisZ i)) := by
  apply linearRay_correct _ _ hf hg
  · intro he; have hh := congrFun he i; simp [axisZ] at hh
  · intro j; simp [axisZ]; split <;> decide
  · exact axes_sound f h

end CubicAffineAxes

/-! Exact original-coordinate minimizers with an unrestricted quadratic part and
at most three essential linear arguments in the cubic part. -/
namespace CubicEssentialMinimum
open CubicPolyhedra TernarySlices CubicDifferences RationalProjection OneRecessionDirection
open IntegerLineOptimizer CubicOrthantReduction IntegerMonoidCover
open CubicFiberReduction CubicEssentialForms CubicRadicalKernel

def inDirection {n : ℕ} (run : Lower n) (f : Objective n) (v : Point n) : Answer (Point n) :=
  let p := affineData f v
  if ∃ i,v i<0 then quadraticChord run f v p.a p.b else quadraticRay run f v p.a p.b

theorem direction_correct {n : ℕ} (run : Lower n) (f : Objective n) (v : Point n)
    (h : select f=some v) (hf : Good run f) (hg : Good run (delta f v)) :
    Correct (evaluate f) nonneg (inDirection run f v) := by
  have hh := select_spec f
  rw [h] at hh
  have he := affine_of_kernel f v hh.2
  unfold inDirection
  dsimp only
  split
  · exact quadraticChord_correct run f hf ⟨hh.1,‹_›⟩ _ _ he
  · rename_i hn
    push_neg at hn
    have hv : v≠0 := by rintro rfl; simpa using hh.1
    exact quadraticRay_correct run f hf hg hv hn _ _ he

private def level : ℕ → OrthantSolver
  | 0 => RankThreeMinimum.localSolve
  | b+1 => fun k f =>
    if k≤3 then RankThreeMinimum.localSolve k f else
      match select f with
      | none => .empty
      | some v => transport TernaryQuadratic.toNatPoint
          (inDirection (CubicOrthantReduction.solve (level b)) f v)

theorem onCells_of_local {n : ℕ} (alg : OrthantSolver) (f : Objective n) (cs : List (Cell n))
    (h : ∀ c∈cs,Correct (fun z => evaluate (pullback c f) (intPoint z)) (fun _ => True)
      (alg c.rays.length (pullback c f))) :
    Correct (evaluate f) (fun x => ∃ c∈cs,c.contains x) (onCells alg f cs) := by
  induction cs with
  | nil => simp [onCells,Correct]
  | cons c cs ih =>
    have hc : Correct (evaluate f) (fun x => c.contains x)
        (transport (param c.anchor c.rays) (alg _ (pullback c f))) := by
      apply transport_correct (D:=fun _ => True)
      · simpa only [pullback_eval] using h c List.mem_cons_self
      · intro x; simp [Cell.contains]
    convert merge_correct hc (ih (fun d hd => h d (List.mem_cons_of_mem _ hd))) using 2
    simp [List.mem_cons,or_and_right,exists_or]

private theorem level_correct (b k : ℕ) (f : Objective k) (hk : k≤3+b)
    (hf : k≤3 ∨ Factors 3 f) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (level b k f) := by
  induction b generalizing k with
  | zero => exact RankThreeMinimum.local_correct _ _ (by omega)
  | succ b ih =>
    by_cases hsmall : k≤3
    · simpa only [level,if_pos hsmall] using RankThreeMinimum.local_correct k f hsmall
    have hfac := hf.resolve_left hsmall
    obtain ⟨v,hv⟩ := select_exists f (by omega : 3<k) hfac
    simp only [level,if_neg hsmall,hv]
    apply TernaryQuadratic.toNat_correct
    apply direction_correct _ _ _ hv
    all_goals
      intro A hA
      simp only [CubicOrthantReduction.solve,(cover_correct A).2]
      apply onCells_of_local
      intro c hc
      have hl := ((cover_correct A).1 c hc).2.2.2
      apply ih _ _ (by omega)
      apply Or.inr
      apply factors_pullback
    · exact hfac
    · exact quadratic_factors _ _ (delta_low f v)

def ChartClass {n : ℕ} (f : Objective n) (A : HPoly n) :=
  ∀ c∈cover A,c.rays.length≤3 ∨ Factors 3 (pullback c f)

/-- Only the input objective and inequalities contribute executable data. -/
def solve {n : ℕ} (f : Objective n) (A : HPoly n) : Answer (Point n) :=
  CubicOrthantReduction.solve (level n) f A

theorem solve_correct {n : ℕ} (f : Objective n) (A : HPoly n) (h : ChartClass f A) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve f A) := by
  simp only [solve,CubicOrthantReduction.solve,(cover_correct A).2]
  apply onCells_of_local
  intro c hc
  have hr : rank A ≤ n := by
    unfold rank; simpa using Submodule.finrank_le (Submodule.span ℝ (realRecession A))
  have hl := ((cover_correct A).1 c hc).2.2.2
  exact level_correct _ _ _ (by omega) (h c hc)

theorem charts_of_factors {n : ℕ} (f : Objective n) (A : HPoly n) (hf : Factors 3 f) :
    ChartClass f A := fun c _ => Or.inr (factors_pullback c f hf)

theorem quadratic_charts {n : ℕ} (f : Objective n) (A : HPoly n)
    (h : (asPolynomial f).totalDegree≤2) : ChartClass f A := by
  apply charts_of_factors
  exact ⟨0,fun _ => 0,QuadraticPullback.quadraticPart f,QuadraticPullback.quadraticPart_low f,
    fun x => by rw [zero_add,QuadraticPullback.quadraticPart_eval f h]⟩

def threshold {n : ℕ} (f : Objective n) (A : HPoly n) (t : ℚ) : Bool :=
  match solve f A with
  | .empty => false
  | .unbounded => true
  | .minimum x => decide (evaluate f x≤t)

theorem threshold_correct {n : ℕ} (f : Objective n) (A : HPoly n) (h : ChartClass f A) (t : ℚ) :
    threshold f A t=true ↔ ∃ x,inPoly A (rational x) ∧ evaluate f x≤t := by
  have H := solve_correct f A h
  unfold threshold
  cases he : solve f A with
  | empty =>
    rw [he] at H
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨x,hx,_⟩; exact H x hx
  | unbounded =>
    rw [he] at H
    obtain ⟨x,hx,ht⟩ := H t
    exact ⟨fun _ => ⟨x,hx,ht.le⟩,fun _ => rfl⟩
  | minimum x =>
    rw [he] at H
    rw [decide_eq_true_eq]
    exact ⟨fun ht => ⟨x,H.1,ht⟩,fun ⟨y,hy,ht⟩ => (H.2 _ hy).trans ht⟩

end CubicEssentialMinimum

/-! A total checked interface. It recognizes every four-ray chart with a
nontrivial rational radical, regardless of the signs of the lower terms. -/
namespace CubicFourDirections
open CubicPolyhedra IntegerLineOptimizer RationalProjection TernarySlices CubicOrthantReduction
open IntegerMonoidCover CubicFiberReduction CubicRadicalKernel CubicEssentialMinimum CertifiedCellOptimizer

def localCheck : LocalSolver := fun k f =>
  if k≤3 then some (RankThreeMinimum.localSolve k f)
  else if k=4 then
    match select f with
    | some v => some (transport TernaryQuadratic.toNatPoint
        (inDirection RankThreeMinimum.solve f v))
    | none => (CubicAffineAxes.axes f).map (fun i => transport TernaryQuadratic.toNatPoint
        (linearRay RankThreeMinimum.solve f (axisZ i)))
  else none

theorem local_sound : Sound localCheck := by
  intro k f a ha
  unfold localCheck at ha
  split at ha
  · cases ha; exact RankThreeMinimum.local_correct _ _ ‹_›
  split at ha
  · cases hv : select f with
    | some v =>
      rw [hv] at ha; cases ha
      apply TernaryQuadratic.toNat_correct
      apply direction_correct _ _ _ hv
      all_goals intro A hA; apply RankThreeMinimum.solve_correct; omega
    | none =>
      rw [hv] at ha
      obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp ha
      apply TernaryQuadratic.toNat_correct
      apply CubicAffineAxes.axis_correct _ _ hi
      all_goals intro A hA; apply RankThreeMinimum.solve_correct; omega
  · cases ha

def checked {n : ℕ} (f : Objective n) (A : HPoly n) := CertifiedCellOptimizer.solve localCheck f A

theorem checked_sound {n : ℕ} (f : Objective n) (A : HPoly n) {a} (h : checked f A=some a) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) a :=
  CertifiedCellOptimizer.solve_sound local_sound f A h

theorem onList_complete (alg : LocalSolver) {n : ℕ} (f : Objective n) (cs : List (Cell n))
    (h : ∀ c∈cs,∃ a,alg c.rays.length (pullback c f)=some a) :
    ∃ a,onList alg f cs=some a := by
  induction cs with
  | nil => exact ⟨_,rfl⟩
  | cons c cs ih =>
    obtain ⟨a,ha⟩ := h c List.mem_cons_self
    obtain ⟨b,hb⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    cases a <;> cases b <;> simp [onList,ha,hb,mergePartial,transport]

theorem checked_complete {n : ℕ} (f : Objective n) (A : HPoly n) (hr : OneRecessionDirection.rank A≤4)
    (h : ∀ c∈cover A,c.rays.length=4 →
      (∃ d,d≠0 ∧ InKernel (pullback c f) d) ∨ (∃ i,CubicAffineAxes.axes (pullback c f)=some i)) : ∃ a,checked f A=some a := by
  apply onList_complete
  intro c hc
  have hk := ((cover_correct A).1 c hc).2.2.2.trans hr
  by_cases hs : c.rays.length≤3
  · simp [localCheck,hs]
  have h4 : c.rays.length=4 := by omega
  have alt := h c hc h4
  have H := select_spec (pullback c f)
  cases he : select (pullback c f) with
  | some v => simp only [localCheck,if_neg hs,if_pos h4,he]; exact ⟨_,rfl⟩
  | none =>
    rw [he] at H
    rcases alt with ⟨d,hn,hd⟩|⟨i,hi⟩
    · exact False.elim (hn (H d hd))
    · simp only [localCheck,if_neg hs,if_pos h4,he,hi,Option.map_some]; exact ⟨_,rfl⟩

end CubicFourDirections

/-! The oriented fourth-coordinate branch of a sheared normal chart. Explicit
sublevel caps may be applied on any actual rational H-polyhedron. -/
namespace CubicNormalSlice
open CubicPolyhedra TernarySlices TernaryLeading IntegerLineOptimizer RationalProjection OneRecessionDirection
open CubicFiberReduction

/-- Young's inequality with the complex displacement represented by its length. -/
theorem square_loss {c t U A : ℝ} (hc : 0<c) (ht : 1≤t) :
    -(A^2/(4*c)) ≤ c*t*U^2-A*U := by
  apply (neg_le_iff_add_nonneg).2
  have e : 0≤(2*c*U-A)^2 := sq_nonneg _
  have hct : 0≤c*(t-1)*U^2 := mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr ht)) (sq_nonneg _)
  have hd : 0<4*c := by positivity
  have he := (div_le_iff₀ hd).2 (by nlinarith only [e] : -(A^2)≤(c*U^2-A*U)*(4*c))
  rw [neg_div] at he
  linarith

/-- In the oriented residual branch the height of the field point need not be bounded. -/
theorem oriented_cap {f t z U a c A B b : ℝ} (hc : 0<c) (ha : 0<a)
    (ht : 1≤t) (hz : 0≤z) (hB : 0≤B)
    (lower : c*t*U^2-A*(1+z)*U+a*z^3-B*(1+z)^2≤f) (level : f≤b) :
    z ≤ max 1 ((max b 0+4*(B+A^2/(4*c)))/a) := by
  by_cases hs : z≤1
  · exact hs.trans (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  apply (le_div_iff₀ ha).2
  let K := B+A^2/(4*c)
  have hK : 0≤K := add_nonneg hB (by positivity)
  have loss := square_loss (U:=U) (A:=A*(1+z)) hc ht
  have he : (A*(1+z))^2/(4*c)=(A^2/(4*c))*(1+z)^2 := by ring
  rw [he] at loss
  have low : a*z^3≤b+K*(1+z)^2 := by dsimp [K]; linarith
  have h1 : 1≤z := le_of_not_ge hs
  have ub : (1+z)^2≤4*z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0≤3*z+1)]
  have hz2 : 1≤z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0≤z+1)]
  have bb : b ≤ max b 0*z^2 := (le_max_left b 0).trans (by
    simpa using mul_le_mul_of_nonneg_left hz2 (le_max_right b 0))
  apply le_of_mul_le_mul_right (a:=z^2) _ (sq_pos_of_pos (by linarith))
  change (z*a)*z^2≤(max b 0+4*K)*z^2
  nlinarith only [low,bb,mul_le_mul_of_nonneg_left ub hK]

/-- Any exact rational sublevel bound in a nonzero rational direction of a
four-variable problem gives a rank-three solve, with the original feasible
point as the reference value. -/
def minimumOnSlab (f : Objective 4) (A : HPoly 4) (a : Fin 4 → ℚ) (l u : ℚ) :=
  RankThreeMinimum.solve f (slab a l u A)

attribute [local irreducible] RankThreeMinimum.solve

set_option maxHeartbeats 800000 in
theorem minimumOnSlab_correct (f : Objective 4) (A : HPoly 4) (a : Fin 4 → ℚ)
    (ha : a≠0) (l u : ℚ) (x₀ : Point 4) (hx₀ : inPoly A (rational x₀))
    (h : ∀ x : Point 4,inPoly A (rational x) → evaluate f x≤evaluate f x₀ →
      l≤dot a (rational x) ∧ dot a (rational x)≤u) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (minimumOnSlab f A a l u) := by
  let D : Point 4 → Prop := fun x => inPoly (slab a l u A) (rational x)
  let E : Point 4 → Prop := fun x => inPoly A (rational x)
  have hr : rank (slab a l u A) ≤ 3 := Nat.le_of_lt_succ (CubicFiberReduction.slab_drop a ha l u A)
  have restricted : Correct (evaluate f) D (minimumOnSlab f A a l u) :=
    RankThreeMinimum.solve_correct f (slab a l u A) hr
  have inc (x : Point 4) (hx : D x) : E x := ((slab_spec a l u A x).1 hx).2
  have dom (x : Point 4) (hx : E x) : ∃ y,D y ∧ evaluate f y≤evaluate f x := by
    by_cases he : evaluate f x≤evaluate f x₀
    · exact ⟨x,(slab_spec a l u A x).2 ⟨h x hx he,hx⟩,le_rfl⟩
    · exact ⟨x₀,(slab_spec a l u A x₀).2 ⟨h x₀ hx₀ le_rfl,hx₀⟩,le_of_not_ge he⟩
  exact BinaryQuadraticMinimum.dominated (a:=minimumOnSlab f A a l u) (D:=D) (E:=E) restricted inc dom

end CubicNormalSlice

/-! Grid certificates and effective height bounds on every nonempty-dimensional orthant. -/
namespace CubicRegularEnds
open CubicPolyhedra IntegerLineOptimizer TernarySlices TernaryLeading
open TernaryCoercive (cost lower_terms)
variable {n : ℕ}

abbrev Grid (n D : ℕ) := Fin (n+1) → Fin (D+1)
def raw {D : ℕ} (u : Grid n D) : Point (n+1) := fun i => (u i).val
noncomputable def rescale {D : ℕ} (u : Grid n D) : Fin (n+1) → ℝ := fun i => (u i).val/(D:ℝ)
def gridCheck (f : Objective (n+1)) (D : ℕ) : Bool :=
  decide (D>0 ∧ ∀ u : Grid n D, (∃ i,(u i).val=D) →
    (3*mass f+1)*(D:ℚ)^2 ≤ lead f (raw u))

theorem rescale_face {D : ℕ} (hD : 0<D) (u : Grid n D) (hu : ∃ i,(u i).val=D) :
    face (rescale u) := by
  have hd : 0<(D:ℝ) := by exact_mod_cast hD
  refine ⟨fun i => ⟨by dsimp [rescale]; positivity,(div_le_one hd).2 (by exact_mod_cast Nat.le_of_lt_succ (u i).isLt)⟩,?_⟩
  obtain ⟨i,hi⟩ := hu
  exact ⟨i,by simp [rescale,hi,ne_of_gt hd]⟩

theorem grid_value (f : Objective (n+1)) {D : ℕ} (hD : 0<D) (u : Grid n D) :
    (lead f (raw u):ℝ)=(D:ℝ)^3*form f (rescale u) := by
  rw [lead_eq,← form_scale]
  congr 1; funext i; simp only [raw,rescale,Int.cast_natCast]; field_simp [ne_of_gt (show 0<(D:ℝ) by exact_mod_cast hD)]

theorem grid_round {D : ℕ} (hD : 0<D) {x : Fin (n+1) → ℝ} (hx : face x) :
    ∃ u : Grid n D,(∃ i,(u i).val=D) ∧ ∀ i, |x i-rescale u i| ≤ 1/(D:ℝ) := by
  have hd : 0<(D:ℝ) := by exact_mod_cast hD
  let u : Grid n D := fun i => ⟨⌊(D:ℝ)*x i⌋₊,by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ⌊(D:ℝ)⌋₊ := Nat.floor_mono (by nlinarith [(hx.1 i).2])
      _ = _ := Nat.floor_natCast D⟩
  obtain ⟨j,hj⟩ := hx.2
  refine ⟨u,⟨j,by simp [u,hj]⟩,fun i => ?_⟩
  have hlo := Nat.floor_le (mul_nonneg hd.le (hx.1 i).1)
  have hhi := Nat.lt_floor_add_one ((D:ℝ)*x i)
  change |x i-(⌊(D:ℝ)*x i⌋₊:ℝ)/D| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd).2 (by linarith)))]
  rw [sub_div' (ne_of_gt hd),div_le_div_iff_of_pos_right hd]; linarith

theorem grid_margin (f : Objective (n+1)) {D : ℕ} (h : gridCheck f D=true)
    {x : Fin (n+1) → ℝ} (hx : face x) : 1/(D:ℝ) ≤ form f x := by
  obtain ⟨hD,hs⟩ := of_decide_eq_true h
  obtain ⟨u,hu,hclose⟩ := grid_round hD hx
  have hd : 0<(D:ℝ) := by exact_mod_cast hD
  have hg : (3*(mass f:ℝ)+1)*(D:ℝ)^2 ≤ (lead f (raw u):ℝ) := by exact_mod_cast hs u hu
  rw [grid_value f hD u] at hg
  have hn : (3*(mass f:ℝ)+1)/(D:ℝ) ≤ form f (rescale u) := by
    apply (div_le_iff₀ hd).2
    apply le_of_mul_le_mul_right (a:= (D:ℝ)^2) _ (sq_pos_of_pos hd)
    nlinarith only [hg]
  have ht := form_lip f hx.1 (rescale_face hD u hu).1 (by positivity) hclose
  have he := (abs_le.mp ht).1
  have a := (div_le_iff₀ hd).1 hn
  have b : -(3*(mass f:ℝ)) / D ≤ form f x-form f (rescale u) := by convert he using 1; ring
  have hb := (div_le_iff₀ hd).1 b
  apply (div_le_iff₀ hd).2; nlinarith only [a,hb]

def Strict (f : Objective (n+1)) := ∀ x : Fin (n+1) → ℝ,face x → 0<form f x

theorem compact_face : IsCompact {x : Fin (n+1) → ℝ | face x} := by
  have hi : IsClosed (⋃ i : Fin (n+1), {x : Fin (n+1) → ℝ | x i=1}) :=
    isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
  convert (isCompact_Icc (α:=Fin (n+1) → ℝ) (a:=0) (b:=1)).inter_right hi using 1
  ext x
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_Icc,Set.mem_iUnion,face,cube,
    Pi.le_def,Pi.zero_apply,Pi.one_apply]
  aesop

theorem grid_exists (f : Objective (n+1)) (hf : Strict f) : ∃ D,gridCheck f D=true := by
  have ne : {x : Fin (n+1) → ℝ | face x}.Nonempty := ⟨1,fun _ => ⟨zero_le_one,le_rfl⟩,0,rfl⟩
  obtain ⟨x,hx,hmin⟩ := (compact_face (n:=n)).exists_isMinOn ne (form_cont f).continuousOn
  have hpos := hf x hx
  obtain ⟨D,hD⟩ := exists_nat_gt ((3*(mass f:ℝ)+1)/form f x)
  have hM : 0 ≤ (mass f:ℝ) := by exact_mod_cast mass_nonneg f
  have hd : 0<(D:ℝ) := (div_pos (by linarith) hpos).trans hD
  have hn : 0<D := by exact_mod_cast hd
  refine ⟨D,decide_eq_true ⟨hn,fun u hu => ?_⟩⟩
  have hg := hmin (show rescale u ∈ {x : Fin (n+1) → ℝ | face x} from rescale_face hn _ hu)
  have hco := (div_lt_iff₀ hpos).1 hD
  have hc : 3*(mass f:ℝ)+1 ≤ D*form f (rescale u) := by nlinarith [mul_le_mul_of_nonneg_left hg hd.le]
  have ht := mul_le_mul_of_nonneg_right hc (sq_nonneg (D:ℝ))
  have hv : (3*(mass f:ℝ)+1)*(D:ℝ)^2 ≤ (lead f (raw u):ℝ) := by
    rw [grid_value f hn u]; nlinarith only [ht]
  exact_mod_cast hv


def height (x : Point (n+1)) : ℤ :=
  (Finset.univ.image x).max' (Finset.univ_nonempty.image _)

theorem max_spec (x : Point (n+1)) : (∀ i,x i ≤ height x) ∧ ∃ i,x i=height x := by
  refine ⟨fun i => Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),?_⟩
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image x) _)
  exact ⟨i,he⟩
theorem lead_margin (f : Objective (n+1)) {D : ℕ} (h : gridCheck f D=true)
    {x : Point (n+1)} (hx : nonneg x) (ht : 0<height x) :
    (height x:ℚ)^3 ≤ D*lead f x := by
  let R : ℝ := height x
  have hr : 0<R := by dsimp [R]; exact_mod_cast ht
  let y : Fin (n+1) → ℝ := fun i => (x i:ℝ)/R
  have hy : face y := by
    obtain ⟨hh,i,hi⟩ := max_spec x
    exact ⟨fun j => ⟨div_nonneg (by exact_mod_cast hx j) hr.le,(div_le_one hr).2 (by dsimp [R]; exact_mod_cast hh j)⟩,
      i,by simp [y,hi,R,ne_of_gt hr]⟩
  have he : (lead f x:ℝ)=R^3*form f y := by
    rw [lead_eq,← form_scale]; congr 1; funext i
    change _ = R*((x i:ℝ)/R); field_simp [ne_of_gt hr]
  have hd : (0:ℝ)<D := by exact_mod_cast (of_decide_eq_true h).1
  have hs := (div_le_iff₀ hd).1 (grid_margin f h hy)
  have hh := mul_le_mul_of_nonneg_left hs (pow_nonneg hr.le 3)
  have hi : (height x:ℝ)^3 ≤ D*(lead f x:ℝ) := by rw [he]; nlinarith only [hh]
  exact_mod_cast hi

def cutoff (f : Objective (n+1)) (D : ℕ) : ℕ := ⌈(D:ℚ)*cost f⌉₊

theorem outside (f : Objective (n+1)) {D : ℕ} (h : gridCheck f D=true) {x : Point (n+1)}
    (hx : nonneg x) (ht : (cutoff f D:ℤ)<height x) : evaluate f 0 ≤ evaluate f x := by
  have hp : 0<height x := (Int.natCast_nonneg _).trans_lt ht
  have h1 : (1:ℚ) ≤ height x := by exact_mod_cast (show 1 ≤ height x by omega)
  have hb := lower_terms f h1 (x:=x) (fun i => ⟨by exact_mod_cast hx i,by exact_mod_cast (max_spec x).1 i⟩)
  have hc : (D:ℚ)*cost f ≤ height x :=
    (Nat.le_ceil _).trans (by exact_mod_cast ht.le)
  have hd : (0:ℚ)<D := by exact_mod_cast (of_decide_eq_true h).1
  have hg := lead_margin f h hx hp
  have hs : cost f * (height x:ℚ)^2 ≤ lead f x := by
    apply le_of_mul_le_mul_left (a:=(D:ℚ)) _ hd
    nlinarith only [hg,mul_le_mul_of_nonneg_right hc (sq_nonneg (height x:ℚ))]
  linarith only [hb,hs]

def inBox (N : ℕ) (x : Point (n+1)) := nonneg x ∧ ∀ i,x i ≤ (N:ℤ)
def points (N : ℕ) : List (Point (n+1)) :=
  (boxPoints (n+1) N).filter fun x => decide (∀ i,0 ≤ x i)

theorem points_spec (N : ℕ) (x : Point (n+1)) : x∈points N ↔ inBox N x := by
  simp only [points,List.mem_filter,boxPoints_spec,decide_eq_true_eq,inBox,nonneg]
  constructor
  · rintro ⟨h,hl⟩; exact ⟨hl,fun i => (le_abs_self _).trans (h i)⟩
  · rintro ⟨hl,hu⟩; exact ⟨fun i => by rw [abs_of_nonneg (hl i)]; exact hu i,hl⟩

def boxMinimum (f : Objective (n+1)) (N : ℕ) := TernaryCoercive.scan (evaluate f) (points N) 0

theorem box_spec (f : Objective (n+1)) (N : ℕ) :
    inBox N (boxMinimum f N) ∧ ∀ x,inBox N x → evaluate f (boxMinimum f N) ≤ evaluate f x := by
  have h := TernaryCoercive.scan_spec (evaluate f) (points N) 0
  refine ⟨?_,fun x hx => h.2.2 x ((points_spec ..).2 hx)⟩
  rcases h.1 with he|hm
  · rw [boxMinimum,he]; exact ⟨fun _ => le_rfl,fun _ => Int.natCast_nonneg _⟩
  · exact (points_spec ..).1 hm

def positiveSolve (f : Objective (n+1)) (D : ℕ) : Answer (Point (n+1)) := .minimum (boxMinimum f (cutoff f D))

theorem positive_correct (f : Objective (n+1)) {D : ℕ} (h : gridCheck f D=true) :
    Correct (evaluate f) nonneg (positiveSolve f D) := by
  have hb := box_spec f (cutoff f D)
  refine ⟨hb.1.1,fun x hx => ?_⟩
  by_cases ht : (cutoff f D:ℤ)<height x
  · exact (hb.2 0 ⟨fun _ => le_rfl,fun _ => Int.natCast_nonneg _⟩).trans (outside f h hx ht)
  · exact hb.2 x ⟨hx,fun i => ((max_spec x).1 i).trans (le_of_not_gt ht)⟩

def negativeGrid (f : Objective (n+1)) (D : ℕ) := decide (∃ u : Grid n D, lead f (raw u)<0)

theorem negative_correct (f : Objective (n+1)) {D : ℕ} (h : negativeGrid f D=true) :
    Correct (evaluate f) nonneg .unbounded := by
  obtain ⟨u,hu⟩ := of_decide_eq_true h
  let v := raw u
  intro B
  obtain ⟨k,hk⟩ := BinaryCoerciveMinimum.descending (onLine f 0 v) (BinaryCoerciveMinimum.clear_negative _ hu) B
  exact ⟨_,TernaryLineDescent.ray_nonneg (y:=0) (fun _ => le_rfl) (v:=v) (fun _ => Int.natCast_nonneg _) k,(restrict_eval ..) ▸ hk⟩

theorem negative_exists (f : Objective (n+1)) {x : Fin (n+1) → ℝ} (hx : face x) (hn : form f x<0) :
    ∃ D,negativeGrid f D=true := by
  have hm : 0 ≤ (mass f:ℝ) := by exact_mod_cast mass_nonneg f
  obtain ⟨D,hD⟩ := exists_nat_gt ((3*(mass f:ℝ)+1)/(-form f x))
  have hd : (0:ℝ)<D := (div_pos (by linarith) (neg_pos.mpr hn)).trans hD
  have hp : 0<D := by exact_mod_cast hd
  obtain ⟨u,hu,hc⟩ := grid_round hp hx
  have hl := (abs_le.mp (form_lip f hx.1 (rescale_face hp u hu).1 (by positivity) hc)).1
  have h₁ := (div_lt_iff₀ (neg_pos.mpr hn)).1 hD
  have h₂ : -(3*(mass f:ℝ))/(D:ℝ) ≤ form f x-form f (rescale u) := by convert hl using 1; ring
  have hs : form f (rescale u)<0 := by
    apply neg_of_mul_neg_right (a:=(D:ℝ)) _ hd.le
    nlinarith only [h₁,(div_le_iff₀ hd).1 h₂]
  have he : (lead f (raw u):ℝ)<0 := by rw [grid_value f hp u]; exact mul_neg_of_pos_of_neg (pow_pos hd _) hs
  exact ⟨D,decide_eq_true ⟨u,by exact_mod_cast he⟩⟩

def Regular (f : Objective (n+1)) := Strict f ∨ ∃ x : Fin (n+1) → ℝ,face x ∧ form f x<0
def passes (f : Objective (n+1)) (D : ℕ) := negativeGrid f D || gridCheck f D

theorem terminates (f : Objective (n+1)) (h : Regular f) : ∃ D,passes f D=true := by
  rcases h with h|⟨x,hx,hn⟩
  · obtain ⟨D,hd⟩ := grid_exists f h; exact ⟨D,by simp [passes,hd]⟩
  · obtain ⟨D,hd⟩ := negative_exists f hx hn; exact ⟨D,by simp [passes,hd]⟩

def run (f : Objective (n+1)) (D : ℕ) : Option (Answer (Point (n+1))) :=
  if negativeGrid f D then some .unbounded else if gridCheck f D then some (positiveSolve f D) else none

theorem run_sound (f : Objective (n+1)) (D : ℕ) {a} (h : run f D=some a) :
    Correct (evaluate f) nonneg a := by
  unfold run at h
  split at h
  · cases h; exact negative_correct f ‹_›
  · split at h
    · cases h; exact positive_correct f ‹_›
    · cases h

def solve (f : Objective (n+1)) (h : Regular f) : Answer (Point (n+1)) :=
  let D := Nat.find (terminates f h)
  if negativeGrid f D then .unbounded else positiveSolve f D

theorem solve_correct (f : Objective (n+1)) (h : Regular f) : Correct (evaluate f) nonneg (solve f h) := by
  unfold solve
  dsimp only
  split <;> rename_i hn
  · exact negative_correct f hn
  · have ht := Nat.find_spec (terminates f h)
    change (_ || _) = true at ht
    rw [Bool.or_eq_true] at ht
    exact positive_correct f (ht.resolve_left hn)


/-- A supplied uniform margin gives a resolution without a search. -/
theorem grid_of_margin (f : Objective (n+1)) {D : ℕ} (hd : 0<D) {μ : ℝ}
    (hm : ∀ x,face x → μ≤form f x) (hD : 3*(mass f:ℝ)+1 ≤ D*μ) :
    gridCheck f D=true := by
  refine decide_eq_true ⟨hd,fun u hu => ?_⟩
  have h := hm _ (rescale_face hd u hu)
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)
  have he := grid_value f hd u
  have H := mul_le_mul_of_nonneg_right (hD.trans hh) (sq_nonneg (D:ℝ))
  have ht : (3*(mass f:ℝ)+1)*(D:ℝ)^2≤(lead f (raw u):ℝ) := by rw [he]; nlinarith only [H]
  exact_mod_cast ht

theorem grid_card (n D : ℕ) : Fintype.card (Grid n D)=(D+1)^(n+1) := by simp [Grid]

end CubicRegularEnds

namespace CubicRegularPolyhedra
open CubicPolyhedra IntegerLineOptimizer OneRecessionDirection CubicOrthantReduction
open IntegerMonoidCover TernarySlices TernaryLeading RationalProjection

def Ready : (k : ℕ) → Objective k → Prop
  | 0,_ => True
  | _+1,f => CubicRegularEnds.Regular f

def localRun : (k : ℕ) → (f : Objective k) → Ready k f → Answer (Fin k → ℕ)
  | 0,f,_ => TernaryQuadratic.binaryRun 0 f
  | _+1,f,h => transport TernaryQuadratic.toNatPoint (CubicRegularEnds.solve f h)

theorem local_correct (k : ℕ) (f : Objective k) (h : Ready k f) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (localRun k f h) := by
  cases k with
  | zero => exact TernaryQuadratic.binaryRun_correct 0 (by decide) f
  | succ k => exact TernaryQuadratic.toNat_correct _ (CubicRegularEnds.solve_correct _ h)

theorem onCone_ready {n : ℕ} (A : HPoly n) (f : Objective n) (hp : TernaryCoerciveCells.onCone f A)
    (c : Cell n) (hc : c∈cover A) : Ready c.rays.length (pullback c f) := by
  have hs : ∀ x,face x → 0<form (pullback c f) x := by
    intro x hx
    have hn : x≠0 := by rintro rfl; obtain ⟨i,hi⟩ := hx.2; simp at hi
    rw [TernaryCoerciveCells.leading_pullback]
    exact hp _ (OrthantRayTransfer.linear_recession A c hc (fun i => (hx.1 i).1))
      (OrthantRayTransfer.linear_ne_zero c ((cover_correct A).1 c hc).2.2.1 hn)
  have aux (k : ℕ) (g : Objective k) (hg : ∀ x,face x → 0<form g x) : Ready k g := by
    cases k with
    | zero => trivial
    | succ k => exact Or.inl hg
  exact aux _ _ hs

def collection {n : ℕ} (f : Objective n) : (cs : List (Cell n)) →
    (∀ c∈cs,Ready c.rays.length (pullback c f)) → Answer (Point n)
  | [],_ => .empty
  | c::cs,h => merge (evaluate f)
    (transport (param c.anchor c.rays) (localRun _ _ (h c List.mem_cons_self)))
    (collection f cs (fun d hd => h d (List.mem_cons_of_mem _ hd)))

theorem collection_correct {n : ℕ} (f : Objective n) (cs : List (Cell n)) (h) :
    Correct (evaluate f) (fun x => ∃ c∈cs,c.contains x) (collection f cs h) := by
  induction cs with
  | nil => simp [collection,Correct]
  | cons c cs ih =>
    let hc := h c List.mem_cons_self
    have hl : Correct (evaluate f) (fun x => c.contains x)
        (transport (param c.anchor c.rays) (localRun _ _ hc)) := by
      apply transport_correct (D:=fun _ => True)
      · simpa only [pullback_eval] using local_correct _ _ hc
      · intro x; simp [Cell.contains]
    convert merge_correct hl (ih (fun d hd => h d (List.mem_cons_of_mem _ hd))) using 2
    simp [List.mem_cons,or_and_right,exists_or]

def solve {n : ℕ} (f : Objective n) (A : TernarySlices.HPoly n) (hp : TernaryCoerciveCells.onCone f A) :=
  collection f (cover A) (onCone_ready A f hp)

theorem solve_correct {n : ℕ} (f : Objective n) (A : TernarySlices.HPoly n)
    (hp : TernaryCoerciveCells.onCone f A) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve f A hp) := by
  simpa only [solve,← (cover_correct A).2] using collection_correct f (cover A) (onCone_ready A f hp)

end CubicRegularPolyhedra

/-! The next homogeneous degree can confine the minimum along the zeros
of a copositive cubic. A compactness argument gives an executable search
over two natural numbers, including when the zero directions are irrational. -/
namespace CubicSecondOrder
open CubicPolyhedra IntegerLineOptimizer TernarySlices TernaryLeading
open CubicDifferences CubicRegularEnds
open TernaryCoerciveCells (leading_append)
variable {n : ℕ}

def monQ {n : ℕ} (m : Monomial n) (x : Fin n → ℝ) : ℝ :=
  match m with
  | .quadratic i j => x i*x j
  | _ => 0

noncomputable def quad (f : Objective (n+1)) (x : Fin (n+1) → ℝ) :=
  (f.map fun t => (t.1:ℝ)*monQ t.2 x).sum

theorem quad_cont (f : Objective (n+1)) : Continuous (quad f) := by
  induction f with
  | nil => exact continuous_const
  | cons t ts ih =>
    change Continuous fun x => (t.1:ℝ)*monQ t.2 x+quad ts x
    apply Continuous.add _ ih
    apply Continuous.mul continuous_const
    rcases t with ⟨c,m⟩
    cases m with
    | quadratic i j => exact (continuous_apply i).mul (continuous_apply j)
    | _ => exact continuous_const

def sumR (x : Fin (n+1) → ℝ) := ∑ i,x i
def liftTerm (c : ℚ) : Monomial (n+1) → Objective (n+1)
  | .quadratic i j => List.ofFn fun t : Fin (n+1) => (c,.cubic t i j)
  | _ => []
def liftQ (f : Objective (n+1)) := f.flatMap fun t => liftTerm t.1 t.2
def aux (f : Objective (n+1)) (M : ℕ) := scale M f ++ liftQ f

theorem leading_scale (f : Objective (n+1)) (c : ℚ) (x : Fin (n+1) → ℝ) : form (scale c f) x=c*form f x := by
  induction f with
  | nil => simp [scale,form]
  | cons t ts ih =>
    change ((c*t.1:ℚ):ℝ)*monH t.2 x+form (scale c ts) x= (c:ℝ)*((t.1:ℝ)*monH t.2 x+form ts x)
    rw [Rat.cast_mul,ih]; ring

theorem leading_lift (f : Objective (n+1)) (x : Fin (n+1) → ℝ) : form (liftQ f) x=sumR x*quad f x := by
  induction f with
  | nil => simp [liftQ,form,quad]
  | cons t ts ih =>
    rcases t with ⟨c,m⟩
    change form (liftTerm c m++liftQ ts) x=sumR x*((c:ℝ)*monQ m x+quad ts x)
    rw [leading_append,ih]
    cases m with
    | quadratic i j =>
      rw [mul_add]; congr 1
      simp only [monQ,liftTerm,form,monH,sumR,List.map_ofFn,Function.comp_def,List.sum_ofFn,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; ring
    | _ => simp [monQ,liftTerm,form,monH]

theorem aux_formula (f : Objective (n+1)) (M : ℕ) (x : Fin (n+1) → ℝ) :
    form (aux f M) x=M*form f x+sumR x*quad f x := by
  rw [aux,leading_append,leading_scale,leading_lift]; simp

def copositive (f : Objective (n+1)) := ∀ x : Fin (n+1) → ℝ,(∀ i,0 ≤ x i) → 0 ≤ form f x
def positiveAtZeros (f : Objective (n+1)) := ∀ x : Fin (n+1) → ℝ,face x → form f x=0 → 0<quad f x

theorem face_sum_pos {x : Fin (n+1) → ℝ} (hx : face x) : 0<sumR x := by
  obtain ⟨i,hi⟩ := hx.2
  dsimp [sumR]
  exact (show 0 < x i from hi ▸ zero_lt_one).trans_le (Finset.single_le_sum (fun j _ => (hx.1 j).1) (Finset.mem_univ i))

theorem regularizer (f : Objective (n+1)) (hc : copositive f) (hp : positiveAtZeros f) :
    ∃ M : ℕ, Strict (aux f M) := by
  let q := fun x => sumR x*quad f x
  have hq : Continuous q := by
    apply Continuous.mul _ (quad_cont f)
    unfold sumR; fun_prop
  let K := {x : Fin (n+1) → ℝ | face x} ∩ {x | q x ≤ 0}
  have hK : IsCompact K := compact_face.inter_right (isClosed_le hq continuous_const)
  by_cases ne : K.Nonempty
  · obtain ⟨u,hu,hmin⟩ := hK.exists_isMinOn ne (form_cont f).continuousOn
    obtain ⟨v,hv,hqmin⟩ := hK.exists_isMinOn ne hq.continuousOn
    have ha : 0<form f u := by
      have hn := hc u (fun i => (hu.1.1 i).1)
      apply lt_of_le_of_ne hn
      intro he
      exact (not_lt_of_ge hu.2) (mul_pos (face_sum_pos hu.1) (hp u hu.1 he.symm))
    obtain ⟨M,hM⟩ := exists_nat_gt (-q v/form f u)
    have hb := (div_lt_iff₀ ha).1 hM
    refine ⟨M, fun x hx => ?_⟩
    rw [aux_formula]
    change 0<(M:ℝ)*form f x+q x
    by_cases hm : x∈K
    · have h₁ := mul_le_mul_of_nonneg_left (hmin hm) (Nat.cast_nonneg (α:=ℝ) M)
      have h₂ : q v ≤ q x := hqmin hm
      linarith only [hb,h₁,h₂]
    · have hqp : 0<q x := lt_of_not_ge (fun hn => hm ⟨hx,hn⟩)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (hc _ (fun i => (hx.1 i).1))) hqp
  · refine ⟨0,fun x hx => ?_⟩
    rw [aux_formula]; simp only [Nat.cast_zero,zero_mul,zero_add]
    exact lt_of_not_ge (fun h => ne ⟨x,hx,h⟩)

def admissible (f : Objective (n+1)) (p : ℕ × ℕ) := gridCheck (aux f p.1) p.2=true

theorem terminates (f : Objective (n+1)) (hc : copositive f) (hp : positiveAtZeros f) :
    ∃ p,admissible f p := by
  obtain ⟨M,hm⟩ := regularizer f hc hp
  obtain ⟨D,hd⟩ := grid_exists _ hm
  exact ⟨(M,D),hd⟩

def linWeight (c : ℚ) : Monomial (n+1) → ℚ
  | .linear _ => |c|
  | _ => 0
def linCost (f : Objective (n+1)) : ℚ := (f.map fun t => linWeight t.1 t.2).sum
def qTerm (c : ℚ) (x : Point (n+1)) : Monomial (n+1) → ℚ
  | .quadratic i j => c*((x i:ℚ)*x j)
  | _ => 0
def lowQ (f : Objective (n+1)) (x : Point (n+1)) : ℚ := (f.map fun t => qTerm t.1 x t.2).sum

theorem lowQ_eq (f : Objective (n+1)) (x : Point (n+1)) : (lowQ f x:ℝ)=quad f (fun i => x i) := by
  induction f with
  | nil => simp [lowQ,quad]
  | cons t ts ih =>
    rcases t with ⟨c,m⟩
    cases m <;> simp [lowQ,quad,monQ,qTerm] at ih ⊢ <;> rw [← ih]

theorem linear_bound (f : Objective (n+1)) (x : Point (n+1)) (hx : nonneg x) :
    evaluate f 0+lead f x+lowQ f x-linCost f*(height x:ℚ) ≤ evaluate f x := by
  induction f with
  | nil => simp [evaluate,lead,onLine,lowQ,linCost]
  | cons t ts ih =>
    rcases t with ⟨c,m⟩
    change c*m.eval 0+evaluate ts 0+(c*(m.onLine 0 x).a+lead ts x)+(qTerm c x m+lowQ ts x)-
      (linWeight c m+linCost ts)*(height x:ℚ) ≤ c*m.eval x+evaluate ts x
    have hm : c*m.eval 0+c*(m.onLine 0 x).a+qTerm c x m-linWeight c m*(height x:ℚ) ≤ c*m.eval x := by
      cases m with
      | linear i => simpa [qTerm,linWeight,Monomial.eval,Monomial.onLine] using
          BinaryCoerciveMinimum.abs_term c (x i) (height x) (by exact_mod_cast hx i) (by exact_mod_cast (max_spec x).1 i)
      | _ => simp [qTerm,linWeight,Monomial.eval,Monomial.onLine]
    rw [add_mul]; linarith only [hm,ih]

def bound (f : Objective (n+1)) (p : ℕ × ℕ) := max p.1 ⌈(n+1:ℕ)*(p.2:ℚ)*linCost f⌉₊

theorem outside (f : Objective (n+1)) (hc : copositive f) (p : ℕ × ℕ) (h : admissible f p)
    (x : Point (n+1)) (hx : nonneg x) (ht : (bound f p:ℤ)<height x) : evaluate f 0 ≤ evaluate f x := by
  let R : ℚ := height x
  let S : ℚ := ∑ i,(x i:ℚ)
  have hnat : (bound f p:ℤ) ≥ 0 := Int.natCast_nonneg _
  have htZ : 0<height x := hnat.trans_lt ht
  have hr : 0<R := by dsimp [R]; exact_mod_cast htZ
  have hR (i) : (x i:ℚ) ≤ R := by dsimp [R]; exact_mod_cast (max_spec x).1 i
  have hX (i) : (0:ℚ) ≤ x i := by exact_mod_cast hx i
  have hS : R ≤ S := by
    obtain ⟨i,hi⟩ := (max_spec x).2
    have he : (x i:ℚ)=R := by dsimp [R]; exact_mod_cast hi
    exact he.ge.trans (Finset.single_le_sum (fun j _ => hX j) (Finset.mem_univ i))
  have hS' : S ≤ (n+1:ℕ)*R := by
    simpa [S] using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hR i))
  have hm' : p.1 ≤ bound f p := le_max_left .. 
  have hc' : ⌈(n+1:ℕ)*(p.2:ℚ)*linCost f⌉₊ ≤ bound f p := le_max_right ..
  have hR' : (bound f p:ℚ) < R := by dsimp [R]; exact_mod_cast ht
  have hm : (p.1:ℚ) ≤ S := (show (p.1:ℚ) ≤ bound f p by exact_mod_cast hm').trans (hR'.le.trans hS)
  have hb : (n+1:ℕ)*(p.2:ℚ)*linCost f ≤ R := (Nat.le_ceil _).trans ((show (⌈(n+1:ℕ)*(p.2:ℚ)*linCost f⌉₊:ℚ) ≤ bound f p by exact_mod_cast hc').trans hR'.le)
  have H : 0 ≤ lead f x := by
    have hnn := hc (fun i => (x i:ℝ)) (fun i => by change (0:ℝ) ≤ x i; exact_mod_cast hx i)
    rw [← lead_eq] at hnn; exact_mod_cast hnn
  have he : lead (aux f p.1) x=(p.1:ℚ)*lead f x+S*lowQ f x := by
    have hr' := aux_formula f p.1 (fun i => (x i:ℝ))
    rw [← lead_eq,← lead_eq,← lowQ_eq] at hr'
    dsimp [S,sumR] at hr' ⊢; exact_mod_cast hr'
  have hd : (0:ℚ)<p.2 := by exact_mod_cast (of_decide_eq_true h).1
  have hg := CubicRegularEnds.lead_margin _ h hx htZ
  change R^3 ≤ p.2*lead (aux f p.1) x at hg
  rw [he] at hg
  have key : R^3 ≤ (p.2:ℚ)*S*(lead f x+lowQ f x) := by
    nlinarith only [hg,mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr hm) H)]
  have pos : 0<lead f x+lowQ f x := pos_of_mul_pos_right ((pow_pos hr 3).trans_le key) (mul_nonneg hd.le (hr.le.trans hS))
  have hhigh : linCost f*R ≤ lead f x+lowQ f x := by
    apply le_of_mul_le_mul_left (a:=((n+1:ℕ):ℚ)*(p.2:ℚ)*R) _ (by positivity)
    nlinarith only [key,mul_le_mul_of_nonneg_right hb (sq_nonneg R),
      mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr hS') pos.le)]
  have hlow := linear_bound f x hx
  change _-linCost f*R ≤ _ at hlow
  linarith only [hlow,hhigh]

instance (f : Objective (n+1)) (p : ℕ × ℕ) : Decidable (admissible f p) := inferInstanceAs (Decidable (_=true))

def solve (f : Objective (n+1)) (hc : copositive f) (hp : positiveAtZeros f) : Answer (Point (n+1)) :=
  .minimum (boxMinimum f (bound f (Encodable.choose (terminates f hc hp))))

theorem solve_correct (f : Objective (n+1)) (hc : copositive f) (hp : positiveAtZeros f) :
    Correct (evaluate f) nonneg (solve f hc hp) := by
  let p := Encodable.choose (terminates f hc hp)
  have h := Encodable.choose_spec (terminates f hc hp)
  have hb := box_spec f (bound f p)
  refine ⟨hb.1.1,fun x hx => ?_⟩
  by_cases ht : (bound f p:ℤ)<height x
  · exact (hb.2 0 ⟨fun _ => le_rfl,fun _ => Int.natCast_nonneg _⟩).trans (outside f hc p h x hx ht)
  · exact hb.2 x ⟨hx,fun i => ((max_spec x).1 i).trans (le_of_not_gt ht)⟩

end CubicSecondOrder

/-! The quadratic unboundedness test for the exact sparse input used by the
ternary optimizer. Its sign certificates are finite cubic-grid computations. -/
namespace CubicNegativeSecondOrder
open CubicPolyhedra TernaryLeading CubicSecondOrder CubicRegularEnds TernarySlices
open MvPolynomial CubicOrthantReduction OrthantRayTransfer IntegerLineOptimizer

variable {n : ℕ}

noncomputable def poly (f : Objective (n+1)) := MvPolynomial.map (algebraMap ℚ ℝ) (asPolynomial f)

theorem degree (f : Objective (n+1)) : (poly f).totalDegree≤3 := by
  apply le_trans _ (encoding_sound f)
  exact Finset.sup_mono (MvPolynomial.support_map_subset ..)

theorem poly_cons (c : ℚ) (m : Monomial (n+1)) (f : Objective (n+1)) :
    poly ((c,m)::f)=C (c:ℝ)*MvPolynomial.map (algebraMap ℚ ℝ) m.asPolynomial+poly f := by
  simp [poly,asPolynomial]

theorem samples (f : Objective (n+1)) (x : Fin (n+1) → ℝ) :
    eval x (poly f)+eval (-x) (poly f)-2*eval 0 (poly f)=2*quad f x ∧
    eval (2 • x) (poly f)-3*eval x (poly f)+3*eval 0 (poly f)-eval (-x) (poly f)=6*form f x := by
  induction f with
  | nil => simp [poly,asPolynomial,quad,form]
  | cons t f ih =>
    obtain ⟨c,m⟩ := t
    simp only [poly_cons,map_add,map_mul,eval_C]
    change _=2*((c:ℝ)*monQ m x+quad f x) ∧ _=6*((c:ℝ)*monH m x+form f x)
    simp only [two_smul,MvPolynomial.eval_zero] at ih
    cases m <;> simp [Monomial.asPolynomial,monQ,monH,Pi.smul_apply,two_smul] <;>
      constructor <;> first | linear_combination ih.1 | linear_combination ih.2

theorem parts (f : Objective (n+1)) (x : Fin (n+1) → ℝ) :
    eval x (homogeneousComponent 2 (poly f))=quad f x ∧
    eval x (homogeneousComponent 3 (poly f))=form f x := by
  have h (t : ℝ) := NegativeLeadingRay.cubic_scale (poly f) (degree f) x t
  have h0 := h 0; have h1 := h 1; have hm := h (-1); have h2 := h 2
  norm_num at h0 h1 hm h2
  have hs := samples f x
  have ht : (2:ℕ) • x=(2:ℝ) • x := by ext i; simp [two_smul]; ring
  rw [ht] at hs
  simp only [MvPolynomial.eval_zero] at hs
  constructor <;> linarith only [h0,h1,hm,h2,hs.1,hs.2]

theorem lattice (f : Objective (n+1)) (u : Fin (n+1) → ℕ) :
    eval (natVec u) (poly f)=(evaluate f (intPoint u):ℝ) := by
  induction f with
  | nil => simp [poly,asPolynomial,evaluate]
  | cons t f ih =>
    obtain ⟨c,m⟩ := t
    rw [poly_cons,map_add,map_mul,eval_C,ih]
    change _=((c*m.eval (intPoint u)+evaluate f (intPoint u):ℚ):ℝ)
    cases m <;> simp [Monomial.asPolynomial,Monomial.eval,intPoint,natVec]

theorem unbounded (f : Objective (n+1)) {x : Fin (n+1) → ℝ} (hx : ∀ i,0≤x i)
    (hc : form f x=0) (hq : quad f x<0) :
    Correct (evaluate f) nonneg (.unbounded : Answer (Point (n+1))) := by
  obtain ⟨h₂,h₃⟩ := parts f x
  have hu := NegativeQuadraticRay.polynomial_negative_quadratic (poly f) (degree f) hx (h₃.trans hc) (h₂.trans_lt hq)
  intro b; obtain ⟨z,_,hz⟩ := hu (b:ℝ)
  dsimp only at hz; rw [lattice] at hz; exact ⟨intPoint z,fun i => Int.natCast_nonneg _,by exact_mod_cast hz⟩

def flipped (f : Objective (n+1)) : Objective (n+1) := f.map fun p => match p.2 with
  | .quadratic _ _ => (-p.1,p.2)
  | _ => p

theorem flip_parts (f : Objective (n+1)) (x : Fin (n+1) → ℝ) :
    form (flipped f) x=form f x ∧ quad (flipped f) x= -quad f x := by
  induction f with
  | nil => simp [flipped,form,quad]
  | cons t f ih =>
    obtain ⟨c,m⟩ := t
    cases m <;> simp [flipped,form,quad,monH,monQ] at ih ⊢ <;> simp [ih.1,ih.2] <;> ring

theorem grid_sign (f : Objective (n+1)) {p : ℕ × ℕ} (hg : admissible f p) {x : Fin (n+1) → ℝ}
    (hx : face x) (hz : form f x=0) : 0<quad f x := by
  have hm := grid_margin (aux f p.1) hg hx
  have hD : 0<p.2 := (of_decide_eq_true hg).1
  rw [aux_formula,hz,mul_zero,zero_add] at hm
  have hp : (0:ℝ)<1/(p.2:ℝ) := by positivity
  exact pos_of_mul_pos_right (hp.trans_le hm) (face_sum_pos hx).le

end CubicNegativeSecondOrder

namespace CubicCriticalTail
open CubicPolyhedra CubicOrthantReduction CubicDifferences IntegerLineOptimizer
open TernaryLeading CubicSecondOrder TernarySlices TernaryLineDescent
open CubicFiberReduction CubicRegularEnds Filter Topology
open TernaryCoerciveCells (leading_append)
variable {n : ℕ}

def castPoint (v : Point (n+1)) : Fin (n+1) → ℝ := fun i => v i
def jetTerm (v x : Fin (n+1) → ℝ) : Monomial (n+1) → ℝ
  | .cubic i j k => x i*v j*v k+v i*x j*v k+v i*v j*x k
  | _ => 0
noncomputable def derivH (f : Objective (n+1)) (v x : Fin (n+1) → ℝ) :=
  (f.map fun t => (t.1:ℝ)*jetTerm v x t.2).sum

theorem derivative (f : Objective (n+1)) (v x : Fin (n+1) → ℝ) :
    HasDerivAt (fun t : ℝ => form f (fun i => v i+t*x i)) (derivH f v x) 0 := by
  induction f with
  | nil => simpa [form,derivH] using hasDerivAt_const (0:ℝ) (0:ℝ)
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change HasDerivAt (fun t : ℝ => (c:ℝ)*monH m (fun i => v i+t*x i)+form ts (fun i => v i+t*x i))
      ((c:ℝ)*jetTerm v x m+derivH ts v x) 0
    apply HasDerivAt.add _ ih
    apply HasDerivAt.const_mul
    have hd (i : Fin (n+1)) : HasDerivAt (fun t : ℝ => v i+t*x i) (x i) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (x i)).const_add (v i)
    cases m with
    | cubic i j k =>
      convert ((hd i).mul (hd j)).mul (hd k) using 1 <;> simp [monH,jetTerm,mul_add,add_mul]
    | _ => exact hasDerivAt_const _ _

theorem gradient_zero (f : Objective (n+1)) (hc : copositive f) {v : Fin (n+1) → ℝ}
    (hv : ∀ i,0<v i) (hz : form f v=0) (x : Fin (n+1) → ℝ) : derivH f v x=0 := by
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ i,0<v i+t*x i := by
    apply Filter.eventually_all.2
    intro i
    have ht : Continuous (fun t : ℝ => v i+t*x i) := by fun_prop
    exact ht.continuousAt.eventually (lt_mem_nhds (by simpa using hv i))
  apply IsLocalMin.hasDerivAt_eq_zero _ (derivative f v x)
  filter_upwards [near] with t ht
  simp only [zero_mul,add_zero,hz]
  exact hc _ (fun i => (ht i).le)

theorem second_identity (f : Objective (n+1)) (v x : Point (n+1)) :
    (evaluate (delta (delta f v) v) x:ℝ)=
      6*form f (castPoint v)+2*derivH f (castPoint v) (castPoint x)+2*quad f (castPoint v) := by
  simp only [delta_eval]
  induction f with
  | nil => simp [evaluate,form,derivH,quad]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    have hm : (m.eval (x+v+v):ℝ)-2*(m.eval (x+v):ℝ)+(m.eval x:ℝ) =
        6*monH m (castPoint v)+2*jetTerm (castPoint v) (castPoint x) m+2*monQ m (castPoint v) := by
      cases m <;> simp [Monomial.eval,monH,jetTerm,monQ,castPoint] <;> ring
    simp only [evaluate,List.map_cons,List.sum_cons,form,derivH,quad] at ih ⊢
    push_cast at ih ⊢
    linear_combination ih+(c:ℝ)*hm

theorem singular_second (f : Objective (n+1)) (hc : copositive f) (v : Point (n+1))
    (hv : ∀ i,0<v i) (hz : lead f v=0) (x : Point (n+1)) :
    evaluate (delta (delta f v) v) x=2*lowQ f v := by
  have he : form f (castPoint v)=0 := by unfold castPoint; rw [← lead_eq]; exact_mod_cast hz
  have hg := gradient_zero f hc (v:=castPoint v) (fun i => by change (0:ℝ)<v i; exact_mod_cast hv i) he (castPoint x)
  have hh := second_identity f v x
  rw [he,hg,show quad f (castPoint v)=(lowQ f v:ℝ) from (lowQ_eq ..).symm] at hh
  simp only [mul_zero,zero_add] at hh
  exact_mod_cast hh

theorem quad_scale (f : Objective (n+1)) (v : Fin (n+1) → ℝ) (r : ℝ) :
    quad f (r • v)=r^2*quad f v := by
  induction f with
  | nil => simp [quad]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change (c:ℝ)*monQ m _+quad ts _=r^2*((c:ℝ)*monQ m v+quad ts v)
    rw [ih]; cases m <;> simp [monQ,Pi.smul_apply,smul_eq_mul] <;> ring

def offset (B : ℕ) : Point (n+1) := fun _ => B
def shift (f : Objective (n+1)) (B : ℕ) := f ++ delta f (offset B)

theorem shift_eval (f : Objective (n+1)) (B : ℕ) (x : Point (n+1)) :
    evaluate (shift f B) x=evaluate f (x+offset B) := by rw [shift,eval_append,delta_eval]; ring

theorem shift_lead (f : Objective (n+1)) (B : ℕ) (x : Fin (n+1) → ℝ) :
    form (shift f B) x=form f x := by
  rw [shift,leading_append]
  have h : form (delta f (offset B)) x=0 := by
    unfold form
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    have hh := delta_low f (offset B) t ht
    rcases t with ⟨c,m⟩
    cases m <;> simp_all [monH,QuadraticPullback.Low]
  rw [h,add_zero]

theorem quad_append (f g : Objective (n+1)) (x : Fin (n+1) → ℝ) :
    quad (f++g) x=quad f x+quad g x := by simp [quad]

theorem quad_scaled (f : Objective (n+1)) (c : ℚ) (x : Fin (n+1) → ℝ) :
    quad (scale c f) x=(c:ℝ)*quad f x := by
  induction f with
  | nil => simp [quad,scale]
  | cons t ts ih =>
    change ((c*t.1:ℚ):ℝ)*monQ t.2 x+quad (scale c ts) x=(c:ℝ)*((t.1:ℝ)*monQ t.2 x+quad ts x)
    rw [Rat.cast_mul,ih]; ring

theorem shift_quad (f : Objective (n+1)) (B : ℕ) (x : Fin (n+1) → ℝ) :
    quad (shift f B) x=quad f x+(B:ℝ)*derivH f x 1 := by
  rw [shift,quad_append]; congr 1
  induction f with
  | nil => simp [delta,quad,derivH]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change quad (scale c (deltaTerm (offset B) m)++delta ts (offset B)) x=
      (B:ℝ)*((c:ℝ)*jetTerm x 1 m+derivH ts x 1)
    rw [quad_append,quad_scaled,ih]
    cases m <;> simp [offset,deltaTerm,quad,monQ,jetTerm] <;> ring

theorem inward_nonneg (f : Objective (n+1)) (hc : copositive f) {x u : Fin (n+1) → ℝ}
    (hx : ∀ i,0 ≤ x i) (hu : ∀ i,0 ≤ u i) (hz : form f x=0) : 0 ≤ derivH f x u := by
  apply ge_of_tendsto (derivative f x u).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0<t := ht
  have he := hc (fun i => x i+t*u i) (fun i => add_nonneg (hx i) (mul_nonneg hp.le (hu i)))
  simpa [hz,smul_eq_mul] using mul_nonneg (inv_nonneg.mpr hp.le) he

theorem deriv_mix (f : Objective (n+1)) (x y : Fin (n+1) → ℝ) (a b : ℝ) :
    derivH f x (fun i => a+b*y i)=a*derivH f x 1+b*derivH f x y := by
  induction f with
  | nil => simp [derivH]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change (c:ℝ)*jetTerm x _ m+derivH ts x _=a*((c:ℝ)*jetTerm x 1 m+derivH ts x 1)+
      b*((c:ℝ)*jetTerm x y m+derivH ts x y)
    rw [ih]; cases m <;> simp [jetTerm] <;> ring

theorem inward_zero (f : Objective (n+1)) (hc : copositive f) {x : Fin (n+1) → ℝ}
    (hx : ∀ i,0 ≤ x i) (hz : form f x=0) (hg : derivH f x 1=0) (y : Fin (n+1) → ℝ) :
    derivH f x y=0 := by
  let a := ∑ i,|y i|
  have hb (i) : |y i| ≤ a := Finset.single_le_sum (f:=fun j => |y j|) (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)
  have hp := inward_nonneg f hc hx (u:=fun i => a+1*y i) (fun i => by change 0≤a+1*y i; linarith only [hb i,neg_le_abs (y i)]) hz
  have hn := inward_nonneg f hc hx (u:=fun i => a+(-1)*y i) (fun i => by change 0≤a+(-1)*y i; linarith only [hb i,le_abs_self (y i)]) hz
  rw [deriv_mix,hg] at hp hn; linarith

def adverse (f : Objective (n+1)) (x : Fin (n+1) → ℝ) := face x ∧ form f x=0 ∧
  (∀ y,derivH f x y=0) ∧ quad f x ≤ 0

theorem regular_tail (f : Objective (n+1)) (hc : copositive f) (hn : ¬∃ x,adverse f x) :
    ∃ B : ℕ,positiveAtZeros (shift f B) := by
  let K := {x : Fin (n+1) → ℝ | face x} ∩ {x | form f x=0} ∩ {x | quad f x ≤ 0}
  have hK : IsCompact K := (compact_face.inter_right (isClosed_eq (form_cont f) continuous_const)).inter_right
    (isClosed_le (quad_cont f) continuous_const)
  let d := fun x : Fin (n+1) → ℝ => derivH f x 1
  have hd : Continuous d := by
    have he : d=fun x => quad (shift f 1) x-quad f x := by
      funext x; dsimp [d]; rw [shift_quad]; simp
    rw [he]; exact (quad_cont _).sub (quad_cont _)
  by_cases hne : K.Nonempty
  · obtain ⟨u,hu,hmin⟩ := hK.exists_isMinOn hne hd.continuousOn
    obtain ⟨v,hv,hq⟩ := hK.exists_isMinOn hne (quad_cont f).continuousOn
    have hu₀ := inward_nonneg f hc (fun i => (hu.1.1.1 i).1) (u:=1) (fun _ => zero_le_one) hu.1.2
    have hdu : 0<d u := by
      apply lt_of_le_of_ne hu₀
      intro hh
      exact hn ⟨u,hu.1.1,hu.1.2,inward_zero f hc (fun i => (hu.1.1.1 i).1) hu.1.2 hh.symm,hu.2⟩
    obtain ⟨B,hB⟩ := exists_nat_gt (-quad f v/d u)
    have hb := (div_lt_iff₀ hdu).1 hB
    refine ⟨B,fun x hx hz => ?_⟩
    rw [shift_lead] at hz
    rw [shift_quad]
    by_cases hm : x∈K
    · have h₁ := mul_le_mul_of_nonneg_left (hmin hm) (Nat.cast_nonneg (α:=ℝ) B)
      have h₂ : quad f v ≤ quad f x := hq hm
      change _ ≤ (B:ℝ)*derivH f x 1 at h₁
      linarith only [hb,h₁,h₂]
    · have hpos : 0<quad f x := lt_of_not_ge (fun h => hm ⟨⟨hx,hz⟩,h⟩)
      exact add_pos_of_pos_of_nonneg hpos (mul_nonneg (Nat.cast_nonneg _) (inward_nonneg f hc
        (fun i => (hx.1 i).1) (u:=1) (fun _ => zero_le_one) hz))
  · refine ⟨0, fun x hx hz => ?_⟩
    rw [shift_lead] at hz
    rw [shift_quad]; simp only [Nat.cast_zero,zero_mul,add_zero]
    exact lt_of_not_ge (fun h => hne ⟨x,⟨hx,hz⟩,h⟩)


/-- A rational test for the inward derivative, obtained from the exact translated quadratic. -/
theorem delta_quad (f : Objective (n+1)) (v : Point (n+1)) :
    (lowQ (delta f 1) v:ℝ)=derivH f (castPoint v) 1 := by
  have h := shift_quad f 1 (castPoint v)
  rw [shift,quad_append] at h
  rw [lowQ_eq]
  change quad (delta f (offset 1)) (castPoint v)=_
  simp only [Nat.cast_one,one_mul] at h
  linarith only [h]

def critical (f : Objective (n+1)) (v : Point (n+1)) := v≠0 ∧ nonneg v ∧ lead f v=0 ∧
  lowQ (delta f 1) v=0 ∧ lowQ f v ≤ 0
instance (f : Objective (n+1)) (v : Point (n+1)) : Decidable (critical f v) :=
  inferInstanceAs (Decidable (v≠0 ∧ (∀ i,0≤v i) ∧ lead f v=0 ∧ lowQ (delta f 1) v=0 ∧ lowQ f v≤0))

def rationalWitness (f : Objective (n+1)) := (∃ x,adverse f x) → ∃ v,critical f v

def fiberAnswer (low : Lower (n+1)) (f : Objective (n+1)) (v : Point (n+1)) : Answer (Point (n+1)) :=
  if lowQ f v<0 then .unbounded else linearRay low f v

theorem fiber_correct (low : Lower (n+1)) (f : Objective (n+1)) (hf : Good low f) (hg : ∀ v,Good low (delta f v)) (hc : copositive f) {v : Point (n+1)} (hv : critical f v) :
    Correct (evaluate f) nonneg (fiberAnswer low f v) := by
  obtain ⟨hne,hn,hz,hvcrit,hq⟩ := hv
  have he : form f (castPoint v)=0 := by unfold castPoint; rw [← lead_eq]; exact_mod_cast hz
  have h₁ : derivH f (castPoint v) 1=0 := by rw [← delta_quad]; exact_mod_cast hvcrit
  have h₂ := inward_zero f hc (x:=castPoint v) (fun i => by change (0:ℝ)≤v i; exact_mod_cast hn i) he h₁
  have hdiff (x : Point (n+1)) : evaluate (delta (delta f v) v) x=2*lowQ f v := by
    have h := second_identity f v x
    rw [he,h₂,show quad f (castPoint v)=(lowQ f v:ℝ) from (lowQ_eq ..).symm] at h
    simp only [mul_zero,zero_add] at h
    exact_mod_cast h
  unfold fiberAnswer
  split <;> rename_i h
  · apply CubicNegativeSecondOrder.unbounded f (x:=castPoint v)
    · intro i; change (0:ℝ)≤(v i:ℝ); exact_mod_cast hn i
    · exact he
    · unfold castPoint; rw [← lowQ_eq]; exact_mod_cast h
  · apply linearRay_correct low f hf (hg v) hne hn
    intro x; have ht := hdiff x; rw [delta_eval] at ht; linarith

def deep (f : Objective (n+1)) (B : ℕ) (p : ℕ × ℕ) : Answer (Point (n+1)) :=
  .minimum (boxMinimum (shift f B) (bound (shift f B) p)+offset B)

theorem deep_correct (f : Objective (n+1)) (hc : copositive f) (B : ℕ) (p : ℕ × ℕ)
    (h : admissible (shift f B) p) :
    Correct (evaluate f) (fun x => ∀ i,(B:ℤ)≤x i) (deep f B p) := by
  let g := shift f B
  let u := boxMinimum g (bound g p)
  have hcop : copositive g := fun x hx => by rw [show g=shift f B from rfl,shift_lead]; exact hc x hx
  have box := box_spec g (bound g p)
  have hmin (x : Point (n+1)) (hx : nonneg x) : evaluate g u ≤ evaluate g x := by
    by_cases ht : (bound g p:ℤ)<height x
    · exact (box.2 0 ⟨fun _ => le_rfl,fun _ => Int.natCast_nonneg _⟩).trans (CubicSecondOrder.outside g hcop p h x hx ht)
    · exact box.2 x ⟨hx,fun i => ((max_spec x).1 i).trans (le_of_not_gt ht)⟩
  refine ⟨fun i => ?_,fun x hx => ?_⟩
  · change (B:ℤ)≤u i+B; have hh : 0≤u i := box.1.1 i; omega
  · let y := x-offset B
    have hy : nonneg y := fun i => sub_nonneg.mpr (hx i)
    have hh := hmin y hy
    change evaluate (shift f B) u≤evaluate (shift f B) y at hh
    rw [shift_eval,shift_eval,show y+offset B=x from sub_add_cancel ..] at hh
    exact hh

def strip (B : ℕ) : Point (n+1) := fun _ => ((B+1:ℕ):ℤ)

def tailAnswer (low : Lower (n+1)) (f : Objective (n+1)) (B : ℕ) (p : ℕ × ℕ) : Answer (Point (n+1)) :=
  merge (evaluate f) (onUnion low f (faces (strip B))) (deep f B p)

theorem tail_correct (low : Lower (n+1)) (f : Objective (n+1)) (hf : Good low f) (hc : copositive f) (B : ℕ) (p : ℕ × ℕ)
    (h : admissible (shift f B) p) : Correct (evaluate f) nonneg (tailAnswer low f B p) := by
  convert merge_correct (onUnion_correct low f hf _ (faces_drop _)) (deep_correct f hc B p h) using 2
  rename_i x; rw [faces_spec]
  constructor
  · intro hx
    by_cases ht : ∀ i,(B:ℤ)≤x i
    · exact Or.inr ht
    · push_neg at ht; obtain ⟨i,hi⟩ := ht; left; refine ⟨hx,i,?_⟩
      simpa [strip] using (show x i<((B+1:ℕ):ℤ) by omega)
  · rintro (h|h)
    · exact h.1
    · exact fun i => (Int.natCast_nonneg _).trans (h i)

/-- The two searches use only rational arithmetic. The proof of the promise is erased. -/
abbrev Certificate (n : ℕ) := Sum (ℕ × ℕ × ℕ) (Point (n+1))
def passes (f : Objective (n+1)) : Certificate n → Prop
  | .inl (B,p) => admissible (shift f B) p
  | .inr v => critical f v
instance (f : Objective (n+1)) (z : Certificate n) : Decidable (passes f z) := by
  cases z with
  | inl p => exact inferInstanceAs (Decidable (admissible (shift f p.1) p.2))
  | inr v => exact inferInstanceAs (Decidable (critical f v))

theorem exists_certificate (f : Objective (n+1)) (hc : copositive f) (hr : rationalWitness f) :
    ∃ w,passes f w := by
  by_cases ha : ∃ x,adverse f x
  · obtain ⟨v,hv⟩ := hr ha; exact ⟨.inr v,hv⟩
  · obtain ⟨B,hp⟩ := regular_tail f hc ha
    have hcop : copositive (shift f B) := fun x hx => by rw [shift_lead]; exact hc x hx
    obtain ⟨p,hs⟩ := CubicSecondOrder.terminates _ hcop hp
    exact ⟨.inl (B,p),hs⟩

def run (low : Lower (n+1)) (f : Objective (n+1)) : Certificate n → Answer (Point (n+1))
  | .inl (B,p) => tailAnswer low f B p
  | .inr v => fiberAnswer low f v
def solve (low : Lower (n+1)) (f : Objective (n+1)) (hc : copositive f) (hr : rationalWitness f) : Answer (Point (n+1)) :=
  run low f (Encodable.choose (exists_certificate f hc hr))

theorem solve_correct (low : Lower (n+1)) (f : Objective (n+1)) (hf : Good low f) (hg : ∀ v,Good low (delta f v)) (hc : copositive f) (hr : rationalWitness f) :
    Correct (evaluate f) nonneg (solve low f hc hr) := by
  let z := Encodable.choose (exists_certificate f hc hr)
  have hz : passes f z := Encodable.choose_spec (exists_certificate f hc hr)
  change Correct _ _ (run low f z)
  cases he : z with
  | inl p => rw [he] at hz; exact tail_correct low f hf hc p.1 p.2 hz
  | inr v => rw [he] at hz; exact fiber_correct low f hf hg hc hz


def rationalRay (x : Fin (n+1) → ℝ) := ∃ (t : ℝ) (v : Point (n+1)),0<t ∧ x=t • castPoint v

theorem rational_witness_of_ray (f : Objective (n+1)) {x : Fin (n+1) → ℝ} (hx : adverse f x)
    (h : rationalRay x) : ∃ v,critical f v := by
  obtain ⟨t,v,ht,rfl⟩ := h
  obtain ⟨hf,hz,hs,hq⟩ := hx
  have hn (i) : 0≤v i := by
    have hnn := (hf.1 i).1
    change 0≤t*(v i:ℝ) at hnn
    exact_mod_cast nonneg_of_mul_nonneg_right hnn ht
  have hv : v≠0 := by
    rintro rfl
    obtain ⟨i,hi⟩ := hf.2
    simp [castPoint] at hi
  have scale_lead := form_scale f (castPoint v) t
  change form f (fun i => t*castPoint v i)=0 at hz
  rw [scale_lead] at hz
  have hL := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ ht.ne')
  have hQ := hq
  rw [quad_scale] at hQ
  have hqv := nonpos_of_mul_nonpos_right hQ (sq_pos_of_pos ht)
  have dg : derivH f (t • castPoint v) 1=t^2*derivH f (castPoint v) 1 := by
    have s := shift_quad f 1 (t • castPoint v)
    have u := shift_quad f 1 (castPoint v)
    rw [quad_scale,quad_scale] at s
    simp only [Nat.cast_one,one_mul] at s u
    rw [u] at s
    linarith only [s,show t^2*(quad f (castPoint v)+derivH f (castPoint v) 1)=
      t^2*quad f (castPoint v)+t^2*derivH f (castPoint v) 1 by ring]
  have hd := hs 1
  rw [dg] at hd
  have hdv := (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ ht.ne')
  refine ⟨v,hv,hn,?_,?_,?_⟩
  · change form f (fun i => (v i:ℝ))=0 at hL
    rw [← lead_eq] at hL; exact_mod_cast hL
  · rw [← delta_quad] at hdv; exact_mod_cast hdv
  · change quad f (fun i => (v i:ℝ))≤0 at hqv
    rw [← lowQ_eq] at hqv; exact_mod_cast hqv

theorem rational_witness (f : Objective (n+1))
    (h : ∀ x,adverse f x → rationalRay x) : rationalWitness f := by
  rintro ⟨x,hx⟩; exact rational_witness_of_ray f hx (h x hx)

end CubicCriticalTail

/-! An adverse singular direction on a rational ray or a two-generator
rational cone of singular zeros has an integral witness. The solver needs
neither the generators nor a supplied decomposition. -/
namespace CubicSingularCones
open CubicPolyhedra TernaryLeading CubicSecondOrder CubicCriticalTail TernarySlices

variable {n : ℕ}

def cross (f : Objective (n+1)) (u v : Point (n+1)) := lowQ f (u+v)-lowQ f u-lowQ f v

theorem quadratic_on_cone (f : Objective (n+1)) (u v : Point (n+1)) (a b : ℝ) :
    quad f (fun i => a*castPoint u i+b*castPoint v i)=
      a^2*(lowQ f u:ℝ)+a*b*(cross f u v:ℝ)+b^2*(lowQ f v:ℝ) := by
  unfold cross
  push_cast
  simp only [lowQ_eq]
  induction f with
  | nil => simp [quad]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    simp only [quad,List.map_cons,List.sum_cons] at ih ⊢
    cases m <;> simp only [monQ,castPoint,Pi.add_apply,Int.cast_add] at ih ⊢ <;> linear_combination ih

/-- A singular cone is described over the reals, with integral generators. -/
def zeroCone (f : Objective (n+1)) (u v : Point (n+1)) := nonneg u ∧ u≠0 ∧ nonneg v ∧ v≠0 ∧
  ∀ a b : ℝ,0≤a → 0≤b →
    let x := fun i => a*castPoint u i+b*castPoint v i
    form f x=0 ∧ ∀ y,derivH f x y=0

def inCone (u v : Point (n+1)) (x : Fin (n+1) → ℝ) := ∃ a b : ℝ,0≤a ∧ 0≤b ∧
  x=fun i => a*castPoint u i+b*castPoint v i

theorem from_parts {f : Objective (n+1)} {w : Point (n+1)} (hn : nonneg w) (hne : w≠0)
    (h : form f (castPoint w)=0 ∧ ∀ y,derivH f (castPoint w) y=0) (hq : lowQ f w≤0) :
    critical f w := by
  refine ⟨hne,hn,?_,?_,hq⟩
  · have he := h.1
    change form f (fun i => (w i:ℝ))=0 at he
    rw [← lead_eq] at he; exact_mod_cast he
  · have he := h.2 1
    rw [← delta_quad] at he; exact_mod_cast he

theorem cone_witness (f : Objective (n+1)) {u v : Point (n+1)} (hc : zeroCone f u v)
    {x : Fin (n+1) → ℝ} (hx : adverse f x) (hin : inCone u v x) : ∃ w,critical f w := by
  obtain ⟨hu,hu',hv,hv',hcone⟩ := hc
  by_cases hA : lowQ f u≤0
  · exact ⟨u,from_parts hu hu' (by simpa using hcone 1 0 zero_le_one le_rfl) hA⟩
  by_cases hC : lowQ f v≤0
  · exact ⟨v,from_parts hv hv' (by simpa using hcone 0 1 le_rfl zero_le_one) hC⟩
  let A := lowQ f u
  let B := cross f u v
  let C := lowQ f v
  have ha : (0:ℝ)<(A:ℝ) := by exact_mod_cast lt_of_not_ge hA
  have hc : (0:ℝ)<(C:ℝ) := by exact_mod_cast lt_of_not_ge hC
  obtain ⟨a,b,ha',hb',rfl⟩ := hin
  have hab : a≠0 ∨ b≠0 := by
    by_contra! h
    obtain ⟨i,hi⟩ := hx.1.2
    simp [h.1,h.2] at hi
  have hq := hx.2.2.2
  rw [quadratic_on_cone] at hq
  change a^2*(A:ℝ)+a*b*(B:ℝ)+b^2*(C:ℝ)≤0 at hq
  have hpa : 0<a := by
    apply lt_of_le_of_ne ha'
    intro hh; subst a; simp only [ne_eq,not_true_eq_false,false_or] at hab
    simp only [ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,zero_add] at hq
    exact (not_lt_of_ge hq) (mul_pos (sq_pos_of_ne_zero hab) hc)
  have hb : (B:ℝ)<0 := by
    by_contra! hh
    have h₁ := mul_pos (sq_pos_of_pos hpa) ha
    have h₂ := mul_nonneg (mul_nonneg ha' hb') hh
    have h₃ := mul_nonneg (sq_nonneg b) hc.le
    linarith only [hq,h₁,h₂,h₃]
  let r : ℚ := -B/(2*C)
  have hCq : 0<C := by exact_mod_cast hc
  have hr : 0<r := div_pos (neg_pos.mpr (by exact_mod_cast hb)) (by positivity)
  have hrelation : 2*(C:ℝ)*(r:ℝ)= -(B:ℝ) := by
    dsimp [r]; push_cast; field_simp; ring
  have hvalue : (A:ℝ)+(r:ℝ)*B+(r:ℝ)^2*C≤0 := by
    have he : a^2*(A:ℝ)+a*b*(B:ℝ)+b^2*(C:ℝ)=
        a^2*((A:ℝ)+(r:ℝ)*B+(r:ℝ)^2*C)+(C:ℝ)*(b-a*(r:ℝ))^2 := by
      linear_combination a*(b-a*(r:ℝ))*hrelation
    rw [he] at hq
    have hss := mul_nonneg hc.le (sq_nonneg (b-a*(r:ℝ)))
    exact nonpos_of_mul_nonpos_right (by linarith only [hq,hss]) (sq_pos_of_pos hpa)
  let w : Point (n+1) := fun i => (r.den:ℤ)*u i+r.num*v i
  have hD : (0:ℝ)<(r.den:ℝ) := by exact_mod_cast r.den_pos
  have hD' : (0:ℤ)<(r.den:ℤ) := by exact_mod_cast r.den_pos
  have hN : 0≤r.num := Rat.num_nonneg.mpr hr.le
  have hw (i) : 0≤w i := add_nonneg (mul_nonneg hD'.le (hu i)) (mul_nonneg hN (hv i))
  have hne : w≠0 := by
    intro h
    apply hu'; funext i
    have hz := congrFun h i
    change (r.den:ℤ)*u i+r.num*v i=0 at hz
    have h₁ := mul_nonneg hN (hv i)
    by_contra! hh
    have := mul_pos hD' (lt_of_le_of_ne (hu i) (Ne.symm hh))
    omega
  have hn : (r.num:ℝ)=(r.den:ℝ)*(r:ℝ) := by
    have hh := Rat.num_div_den r
    have eq : (r.num:ℚ)=r*r.den := (div_eq_iff (by exact_mod_cast r.den_nz)).1 hh
    exact_mod_cast eq.trans (mul_comm ..)
  have he : castPoint w=fun i => (r.den:ℝ)*castPoint u i+(r.num:ℝ)*castPoint v i := by
    funext i; simp [castPoint,w]
  have hz := hcone (r.den:ℝ) (r.num:ℝ) hD.le (by exact_mod_cast hN)
  rw [← he] at hz
  refine ⟨w,from_parts hw hne hz ?_⟩
  have heq := quadratic_on_cone f u v (r.den:ℝ) (r.num:ℝ)
  rw [← he,hn] at heq
  change quad f (castPoint w)=_*(A:ℝ)+_*(B:ℝ)+_*(C:ℝ) at heq
  have bound := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (r.den:ℝ)) hvalue
  have hwq : quad f (castPoint w)≤0 := by nlinarith only [bound,heq]
  change quad f (fun i => (w i:ℝ))≤0 at hwq; rw [← lowQ_eq] at hwq; exact_mod_cast hwq

theorem rational_witness_of_cones (f : Objective (n+1))
    (h : ∀ x,adverse f x → ∃ u v,zeroCone f u v ∧ inCone u v x) : rationalWitness f := by
  rintro ⟨x,hx⟩; obtain ⟨u,v,huv,he⟩ := h x hx
  exact cone_witness f huv hx he

end CubicSingularCones

/-! Original-polyhedron rank-four optimization with rational singular cones,
including adverse irrational directions inside two-generator rational cones. -/
namespace CubicFourCritical
open CubicPolyhedra IntegerLineOptimizer CubicOrthantReduction IntegerMonoidCover
open CubicCriticalTail TernarySlices RationalProjection OneRecessionDirection

def Ready (k : ℕ) (f : Objective k) : Prop :=
  if h : k=4 then
    let g : Objective 4 := h ▸ f
    CubicSecondOrder.copositive g ∧ rationalWitness g
  else k≤3

def localRun (k : ℕ) (f : Objective k) (h : Ready k f) : Answer (Fin k → ℕ) := by
  by_cases h4 : k=4
  · subst k
    exact transport TernaryQuadratic.toNatPoint (CubicCriticalTail.solve RankThreeMinimum.solve f h.1 h.2)
  · exact RankThreeMinimum.localSolve k f

attribute [local irreducible] RankThreeMinimum.solve CubicCriticalTail.solve

theorem local_correct (k : ℕ) (f : Objective k) (h : Ready k f) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (localRun k f h) := by
  unfold localRun
  split
  · subst k
    apply TernaryQuadratic.toNat_correct
    apply CubicCriticalTail.solve_correct
    · intro A hA; exact RankThreeMinimum.solve_correct _ A (Nat.le_of_lt_succ hA)
    · intro v A hA; exact RankThreeMinimum.solve_correct _ A (Nat.le_of_lt_succ hA)
  · rename_i h4
    apply RankThreeMinimum.local_correct
    simpa only [Ready,dif_neg h4] using h

def collection {n : ℕ} (f : Objective n) : (cs : List (Cell n)) →
    (∀ c∈cs,Ready c.rays.length (pullback c f)) → Answer (Point n)
  | [],_ => .empty
  | c::cs,h => merge (evaluate f)
    (transport (param c.anchor c.rays) (localRun _ _ (h c List.mem_cons_self)))
    (collection f cs (fun d hd => h d (List.mem_cons_of_mem _ hd)))

theorem collection_correct {n : ℕ} (f : Objective n) (cs : List (Cell n)) (h) :
    Correct (evaluate f) (fun x => ∃ c∈cs,c.contains x) (collection f cs h) := by
  induction cs with
  | nil => simp [collection,Correct]
  | cons c cs ih =>
    let hc := h c List.mem_cons_self
    have hl : Correct (evaluate f) (fun x => c.contains x)
        (transport (param c.anchor c.rays) (localRun _ _ hc)) := by
      apply transport_correct (D:=fun _ => True)
      · simpa only [pullback_eval] using local_correct _ _ hc
      · intro x; simp [Cell.contains]
    convert merge_correct hl (ih (fun d hd => h d (List.mem_cons_of_mem _ hd))) using 2
    simp [List.mem_cons,or_and_right,exists_or]

def solve {n : ℕ} (f : Objective n) (A : HPoly n)
    (h : ∀ c∈cover A,Ready c.rays.length (pullback c f)) :=
  collection f (cover A) h

theorem solve_correct {n : ℕ} (f : Objective n) (A : HPoly n) (h) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve f A h) := by
  simpa only [solve,← (cover_correct A).2] using collection_correct f (cover A) h

theorem cones_ready (f : Objective 4) (hc : CubicSecondOrder.copositive f)
    (h : ∀ x,adverse f x → ∃ u v,CubicSingularCones.zeroCone f u v ∧ CubicSingularCones.inCone u v x) :
    Ready 4 f := ⟨hc,CubicSingularCones.rational_witness_of_cones f h⟩

end CubicFourCritical

/-! A direct bit bound for the uniformly positive stratum. Signed mixed
cubics can be admitted by a coefficient test with an explicit margin. -/
namespace CubicDominantMinima
open CubicPolyhedra TernarySlices IntegerLineOptimizer TernaryLeading CubicRegularEnds
open TernaryCoercive (cost lower_terms)
open CubicOrthantReduction (eval_append)
variable {n : ℕ}

def diagonal (a : Fin n → ℚ) : Objective n :=
  (List.finRange n).map (fun i => (a i,.cubic i i i))

theorem diagonal_value (a : Fin n → ℚ) (x : Fin n → ℝ) :
    form (diagonal a) x=∑ i,(a i:ℝ)*x i^3 := by
  simp [form,diagonal,monH,← List.ofFn_eq_map,List.sum_ofFn,Function.comp_def,pow_succ,mul_assoc]

theorem residual_bound (f : Objective n) {x : Fin n → ℝ} (hx : cube x) :
    |form f x|≤(mass f:ℝ) := by
  induction f with
  | nil => simp [form,mass]
  | cons t ts ih =>
    obtain ⟨a,m⟩ := t
    have unit (i : Fin n) : |x i|≤1 := by rw [abs_of_nonneg (hx i).1]; exact (hx i).2
    have hh : |monH m x|≤1 := by
      cases m with
      | cubic i j k =>
        simp only [monH,abs_mul]
        exact (mul_le_one₀ (mul_le_one₀ (unit i) (abs_nonneg _) (unit j)) (abs_nonneg _) (unit k))
      | _ => simp [monH]
    change |(a:ℝ)*monH m x+form ts x|≤((|a|+mass ts:ℚ):ℝ)
    rw [Rat.cast_add,Rat.cast_abs]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_left hh (abs_nonneg (a:ℝ))) ih

theorem quadratic_lead_zero (q : Objective n) (hq : QuadraticPullback.IsQuadratic q) (x : Fin n → ℝ) :
    form q x=0 := by
  unfold form
  apply List.sum_eq_zero
  intro b hb
  obtain ⟨⟨a,m⟩,hm,rfl⟩ := List.mem_map.mp hb
  have hl := hq _ hm
  cases m <;> simp_all [QuadraticPullback.Low,monH]

theorem dominant_margin (a : Fin n → ℚ) (g q : Objective n) (hq : QuadraticPullback.IsQuadratic q)
    (ε : ℚ) (he : 0<ε) (ha : ∀ i,ε+mass g≤a i) {x : Fin n → ℝ} (hx : face x) :
    (ε:ℝ) ≤ form (diagonal a++g++q) x := by
  rw [TernaryCoerciveCells.leading_append,TernaryCoerciveCells.leading_append,diagonal_value,quadratic_lead_zero q hq,add_zero]
  obtain ⟨j,hj⟩ := hx.2
  have ll (i : Fin n) : (0:ℝ)≤a i := by exact_mod_cast ((add_nonneg he.le (mass_nonneg g)).trans (ha i))
  have term := Finset.single_le_sum (f:=fun i => (a i:ℝ)*x i^3)
    (fun i _ => mul_nonneg (ll i) (pow_nonneg (hx.1 i).1 _)) (Finset.mem_univ j)
  dsimp only at term
  rw [hj,one_pow,mul_one] at term
  have neg := (abs_le.mp (residual_bound g hx.1)).1
  have hp : (ε:ℝ)+(mass g:ℝ)≤(a j:ℝ) := by exact_mod_cast ha j
  linarith

def directBound (f : Objective (n+1)) (ε : ℚ) := ⌈cost f/ε⌉₊

theorem direct_outside (f : Objective (n+1)) (ε : ℚ) (he : 0<ε)
    (hm : ∀ y,face y → (ε:ℝ)≤form f y) (x : Point (n+1)) (hx : nonneg x)
    (ht : (directBound f ε:ℤ)<height x) : evaluate f 0 < evaluate f x := by
  let R := height x
  have hpos : (0:ℤ)<R := (Int.natCast_nonneg _).trans_lt ht
  have hr : (0:ℝ)<R := by exact_mod_cast hpos
  have hq : (0:ℚ)<R := by exact_mod_cast hpos
  let y : Fin (n+1) → ℝ := fun i => (x i:ℝ)/R
  have hy : face y := by
    obtain ⟨hb,i,hi⟩ := max_spec x
    refine ⟨fun j => ⟨div_nonneg (by exact_mod_cast hx j) hr.le,(div_le_one hr).2 (by exact_mod_cast hb j)⟩,
      i,?_⟩
    simp [y,hi,R,ne_of_gt hr]
  have H : (lead f x:ℝ)=(R:ℝ)^3*form f y := by
    rw [lead_eq,← form_scale]; congr 1; funext i
    change _=(R:ℝ)*((x i:ℝ)/R); field_simp
  have lead' : (R:ℚ)^3*ε≤lead f x := by exact_mod_cast (H ▸ mul_le_mul_of_nonneg_left (hm y hy) (pow_nonneg hr.le 3) : (R:ℝ)^3*ε≤(lead f x:ℝ))
  have low := lower_terms f (R:=(R:ℚ)) (by exact_mod_cast (show (1:ℤ)≤R by omega))
    (x:=x) (fun i => ⟨by exact_mod_cast hx i,by exact_mod_cast (max_spec x).1 i⟩)
  have hcut : cost f/ε < (R:ℚ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast ht)
  have hh := (div_lt_iff₀ he).mp hcut
  nlinarith only [mul_lt_mul_of_pos_right hh (sq_pos_of_pos hq),lead',low]

def direct (f : Objective (n+1)) (ε : ℚ) := boxMinimum f (directBound f ε)

theorem direct_correct (f : Objective (n+1)) (ε : ℚ) (he : 0<ε)
    (hm : ∀ y,face y → (ε:ℝ)≤form f y) :
    Correct (evaluate f) nonneg (.minimum (direct f ε)) ∧
      ∀ i,direct f ε i≤(directBound f ε:ℤ) := by
  have h := box_spec f (directBound f ε)
  refine ⟨⟨h.1.1,fun x hx => ?_⟩,h.1.2⟩
  by_cases ht : (directBound f ε:ℤ)<height x
  · exact (h.2 0 ⟨fun _ => le_rfl,fun _ => Int.natCast_nonneg _⟩).trans (direct_outside f ε he hm x hx ht).le
  · exact h.2 x ⟨hx,fun i => ((max_spec x).1 i).trans (le_of_not_gt ht)⟩

theorem binary_box (f : Objective (n+1)) (ε : ℚ) (L : ℕ) (he : 0<ε)
    (hm : cost f≤2^L) (hs : 1≤ε*2^L) :
    directBound f ε≤2^(2*L) := by
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ he).2
  push_cast
  have h := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℚ)≤2^L)
  rw [two_mul,pow_add]; nlinarith only [h,hm]

end CubicDominantMinima

/-! Binary length is measured on the actual reduced rational input fields.
Each numerator and the positive margin denominator are charged their bit lengths. -/
namespace CubicBinaryWitness
open CubicPolyhedra IntegerLineOptimizer TernarySlices TernaryLeading CubicDominantMinima
open TernaryCoercive (cost costTerm)
variable {n : ℕ}

def bits (t : ℕ) := t.log2+1
def numBits (f : Objective n) := (f.map fun t => bits t.1.num.natAbs).sum
def numTotal (f : Objective n) := (f.map fun t => t.1.num.natAbs).sum
def charged (f : Objective n) (ε : ℚ) := numBits f+bits ε.den

theorem total_lt (f : Objective n) : numTotal f<2^numBits f := by
  induction f with
  | nil => simp [numTotal,numBits]
  | cons t ts ih =>
    let a := t.1.num.natAbs
    have hA := Nat.lt_log2_self (n:=a)
    change a+numTotal ts<2^(bits a+numBits ts)
    change a<2^bits a at hA
    rw [pow_add]
    have H := Nat.mul_le_mul (Nat.succ_le_of_lt hA) (Nat.succ_le_of_lt ih)
    nlinarith only [H,Nat.zero_le (a*numTotal ts)]

theorem abs_le_num (a : ℚ) : |a|≤(a.num.natAbs:ℚ) := by
  have hd : (1:ℚ)≤a.den := by exact_mod_cast a.den_pos
  have eq : |a.num|=(a.num.natAbs:ℤ) := (Int.natCast_natAbs ..).symm
  have eq' : |(a.num:ℚ)|=(a.num.natAbs:ℚ) := by rw [← Int.cast_abs,eq]; rfl
  calc |a| = |(a.num:ℚ)/(a.den:ℚ)| := congrArg abs (Rat.num_div_den a).symm
       _ ≤ _ := by rw [abs_div,abs_of_nonneg (zero_le_one.trans hd),eq']; exact div_le_self (by positivity) hd

theorem cost_le (f : Objective n) : cost f≤(numTotal f:ℚ) := by
  induction f with
  | nil => simp [cost,numTotal]
  | cons t ts ih =>
    simp only [numTotal,List.map_cons,List.sum_cons,Nat.cast_add] at *
    change costTerm t.1 t.2+cost ts≤_
    apply add_le_add _ ih
    cases t.2 <;> first | exact abs_le_num _ | exact Nat.cast_nonneg _

theorem encoded_box (f : Objective (n+1)) (ε : ℚ) (he : 0<ε) :
    directBound f ε ≤ 2^charged f ε := by
  have num : (1:ℤ)≤ε.num := Rat.num_pos.mpr he
  have hd : (0:ℚ)<ε.den := by exact_mod_cast ε.den_pos
  have unit : 1≤ε*(ε.den:ℚ) := by
    calc (1:ℚ) ≤ ε.num := by exact_mod_cast num
         _ = ε*(ε.den:ℚ) := by nth_rw 2 [← Rat.num_div_den ε]; field_simp
  have bit := Nat.lt_log2_self (n:=ε.den)
  have hc : cost f≤(2:ℚ)^numBits f := (cost_le f).trans (by exact_mod_cast (total_lt f).le)
  have hm : (ε.den:ℚ)≤2^bits ε.den := by exact_mod_cast bit.le
  have H := mul_le_mul_of_nonneg_left (unit.trans (mul_le_mul_of_nonneg_left hm he.le)) (show (0:ℚ)≤2^numBits f by positivity)
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ he).2
  simp only [charged,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  nlinarith only [hc,H]

def accept (f : Objective (n+1)) (ε b : ℚ) (x : Point (n+1)) : Bool :=
  decide ((∀ i,0≤x i ∧ x i≤(2^charged f ε:ℕ)) ∧ evaluate f x≤b)

theorem verifier_complete (f : Objective (n+1)) (ε b : ℚ) (he : 0<ε)
    (hm : ∀ y,face y → (ε:ℝ)≤form f y) :
    (∃ x,nonneg x ∧ evaluate f x≤b) ↔ ∃ x,accept f ε b x=true := by
  constructor
  · rintro ⟨w,hw,hb⟩
    obtain ⟨⟨hx,hmin⟩,hu⟩ := direct_correct f ε he hm
    refine ⟨_,decide_eq_true ⟨fun i => ⟨hx i,(hu i).trans (by exact_mod_cast encoded_box f ε he)⟩,(hmin _ hw).trans hb⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨hn,hb⟩ := of_decide_eq_true hx
    exact ⟨_,fun i => (hn i).1,hb⟩

theorem candidate_count (k L : ℕ) :
    Fintype.card (Fin k → Fin (2^L+1)) ≤ 2^((L+1)*k) := by
  simp only [Fintype.card_fun,Fintype.card_fin]
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have := Nat.one_le_two_pow (n:=L)
  rw [pow_succ]; omega

end CubicBinaryWitness

/-! A sparse reduction from Boolean 3-CNF to the zero threshold, preserving an
arbitrarily prescribed exact recession rank. Every constructed domain contains zero. -/
namespace CubicThresholdReduction
open CubicPolyhedra CubicOrthantReduction RationalProjection OneRecessionDirection TernarySlices

variable {p r : ℕ}
abbrev Literal (p : ℕ) := Fin p × Bool
abbrev Clause (p : ℕ) := Literal p × Literal p × Literal p

def trueLit (a : Fin p → Bool) (l : Literal p) : Bool := a l.1 == l.2
def trueClause (a : Fin p → Bool) (c : Clause p) : Bool :=
  trueLit a c.1 || trueLit a c.2.1 || trueLit a c.2.2

def domain (p r : ℕ) : HPoly (p+r) :=
  orthant (p+r) ++ (List.finRange p).map (fun i => ⟨axis (i.castAdd r),1⟩)

theorem domain_spec (x : Point (p+r)) :
    inPoly (domain p r) (rational x) ↔ nonneg x ∧ ∀ i : Fin p,x (i.castAdd r)≤1 := by
  simp only [domain,inPoly,List.forall_mem_append,List.forall_mem_map,List.mem_finRange,
    forall_true_left,axis_eval,rational]
  constructor
  · rintro ⟨h,hb⟩; exact ⟨(orthant_spec ..).1 h,fun i => by exact_mod_cast hb i⟩
  · rintro ⟨h,hb⟩; exact ⟨(orthant_spec ..).2 h,fun i => by exact_mod_cast hb i⟩

theorem domain_rows (p r : ℕ) : (domain p r).length=2*p+r := by
  simp [domain,orthant]; omega

theorem rec_spec (x : Fin (p+r) → ℝ) :
    x∈realRecession (domain p r) ↔ (∀ i,0≤x i) ∧ ∀ i : Fin p,x (i.castAdd r)=0 := by
  simp only [realRecession,Set.mem_setOf_eq,domain,orthant,List.forall_mem_append,
    List.forall_mem_map,List.mem_finRange,forall_true_left]
  have ident (i : Fin (p+r)) : (∑ j,((axis i j:ℚ):ℝ)*x j)=x i := by
    simp [axis,apply_ite (fun x : ℚ => (x:ℝ)),ite_mul]
  simp only [Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib,neg_nonpos,ident]
  constructor
  · rintro ⟨h,h'⟩; exact ⟨h,fun i => le_antisymm (h' i) (h _)⟩
  · rintro ⟨h,h'⟩; exact ⟨h,fun i => (h' i).le⟩

def extend (p r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] (Fin (p+r) → ℝ) where
  toFun z := Fin.append 0 z
  map_add' v w := by ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  map_smul' a v := by ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem rank_exact (p r : ℕ) : rank (domain p r)=r := by
  let E := extend p r
  have inj : Function.Injective E := by
    intro v w he; funext i
    simpa [E,extend] using congrFun he (Fin.natAdd p i)
  have heq : Submodule.span ℝ (realRecession (domain p r))=LinearMap.range E := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      refine ⟨fun j => x (Fin.natAdd p j),?_⟩
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa [E,extend] using (((rec_spec x).1 hx).2 j).symm
      · simp [E,extend]
    · rintro _ ⟨z,rfl⟩
      let u : Fin r → ℝ := fun i => max (z i) 0
      let w : Fin r → ℝ := fun i => max (-z i) 0
      have hw : z=u-w := by ext i; dsimp [u,w]; cases le_total (z i) 0 <;> simp_all
      have mem (v : Fin r → ℝ) (h : ∀ i,0≤v i) : E v∈realRecession (domain p r) := by
        apply (rec_spec _).2; constructor
        · intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [E,extend,h]
        · simp [E,extend]
      rw [hw,map_sub]
      exact Submodule.sub_mem _ (Submodule.subset_span (mem u (fun _ => le_max_right ..)))
        (Submodule.subset_span (mem w (fun _ => le_max_right ..)))
  rw [rank,heq,LinearMap.finrank_range_of_inj inj]; simp

def factorsOf (r : ℕ) (l : Literal p) : List (Factor (p+r)) :=
  if l.2 then [(1,none),(-1,some (l.1.castAdd r))] else [(1,some (l.1.castAdd r))]

def penalty (r : ℕ) (c : Clause p) : Objective (p+r) :=
  expand3 1 (factorsOf r c.1) (factorsOf r c.2.1) (factorsOf r c.2.2)

def tail (p r : ℕ) : Objective (p+r) :=
  (List.finRange r).map (fun j => (1,.cubic (Fin.natAdd p j) (Fin.natAdd p j) (Fin.natAdd p j)))

def objective (r : ℕ) (cs : List (Clause p)) : Objective (p+r) :=
  cs.flatMap (penalty r) ++ tail p r

def point (a : Fin p → Bool) (y : Fin r → ℤ) : Point (p+r) :=
  Fin.append (fun i => if a i then 1 else 0) y

theorem feasible_point (a : Fin p → Bool) (y : Fin r → ℤ) (h : ∀ i,0≤y i) :
    inPoly (domain p r) (rational (point a y)) := by
  apply (domain_spec _).2; constructor
  · intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [point]; split <;> decide
    · simpa [point] using h j
  · intro i; simp [point]; split <;> decide

theorem decode {x : Point (p+r)} (hx : inPoly (domain p r) (rational x)) :
    ∃ a y,(∀ i,0≤y i) ∧ x=point a y := by
  let a (i : Fin p) := decide (x (i.castAdd r)=1)
  let y (j : Fin r) := x (Fin.natAdd p j)
  obtain ⟨hn,hu⟩ := (domain_spec x).1 hx
  refine ⟨a,y,fun i => hn _,?_⟩
  ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [point,Fin.append_left,a,decide_eq_true_eq]
    split <;> have := hn (j.castAdd r) <;> have := hu j <;> omega
  · simp [point,y]

theorem literal_value (r : ℕ) (a : Fin p → Bool) (y : Fin r → ℤ) (l : Literal p) :
    ((factorsOf r l).map (fun t => t.1*factorValue (point a y) t.2)).sum=
      if trueLit a l then 0 else 1 := by
  obtain ⟨i,b⟩ := l; cases b <;> cases ha : a i <;>
    norm_num [factorsOf,trueLit,point,factorValue,ha]

theorem penalty_value (r : ℕ) (a : Fin p → Bool) (y : Fin r → ℤ) (c : Clause p) :
    evaluate (penalty r c) (point a y)=if trueClause a c then 0 else 1 := by
  rw [penalty,expand3_eval,literal_value,literal_value,literal_value]
  unfold trueClause
  cases trueLit a c.1 <;> cases trueLit a c.2.1 <;> cases trueLit a c.2.2 <;> norm_num

theorem score (cs : List (Clause p)) (a : Fin p → Bool) (y : Fin r → ℤ) :
    evaluate (objective r cs) (point a y)=
      ((cs.filter (fun c => !(trueClause a c))).length:ℚ) + ∑ j,(y j:ℚ)^3 := by
  induction cs with
  | nil =>
    simp [objective,tail,point,evaluate,Monomial.eval,← List.ofFn_eq_map,List.sum_ofFn,
      Function.comp_def,pow_succ]
  | cons c cs ih =>
    simp only [objective,List.flatMap_cons,List.append_assoc] at ⊢
    rw [eval_append,penalty_value]
    change _+evaluate (objective r cs) (point a y)=_
    rw [ih]
    cases he : trueClause a c <;> simp [he,List.filter_cons]
    ring

theorem threshold_zero (r : ℕ) (cs : List (Clause p)) :
    (∃ x,inPoly (domain p r) (rational x) ∧ evaluate (objective r cs) x≤0) ↔
      ∃ a : Fin p → Bool,∀ c∈cs,trueClause a c=true := by
  constructor
  · rintro ⟨x,hx,hv⟩
    obtain ⟨a,y,hy,rfl⟩ := decode hx
    rw [score] at hv
    have ht : 0≤ ∑ j,(y j:ℚ)^3 := Finset.sum_nonneg (fun j _ => pow_nonneg (by exact_mod_cast hy j) _)
    have hz : ((cs.filter (fun c => !(trueClause a c))).length:ℚ)≤0 := by linarith
    have he : cs.filter (fun c => !(trueClause a c))=[] := List.length_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (by exact_mod_cast hz))
    refine ⟨a,fun c hc => ?_⟩
    by_contra h
    have hm : c∈cs.filter (fun c => !(trueClause a c)) := List.mem_filter.mpr ⟨hc,by simpa using h⟩
    simp [he] at hm
  · rintro ⟨a,ha⟩
    have he : cs.filter (fun c => !(trueClause a c))=[] := List.filter_eq_nil_iff.mpr (by simpa using ha)
    exact ⟨point a (0 : Fin r → ℤ),feasible_point _ _ (fun _ => le_rfl),by simp [score,he]⟩

theorem penalty_length (r : ℕ) (c : Clause p) : (penalty r c).length≤8 := by
  obtain ⟨⟨i,bi⟩,⟨j,bj⟩,k,bk⟩ := c
  cases bi <;> cases bj <;> cases bk <;> simp [penalty,factorsOf,expand3]

theorem sparse_size (r : ℕ) (cs : List (Clause p)) :
    (objective r cs).length≤8*cs.length+r := by
  induction cs with
  | nil => simp [objective,tail]
  | cons c cs ih =>
    have h := penalty_length r c
    simp only [objective,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    omega

end CubicThresholdReduction

/-! Exact padding preserves thresholds at fixed dimension, including 3 to 4 and 3 to 5. -/
namespace CubicRankPadding
open CubicPolyhedra TernarySlices CubicThresholdReduction CubicOrthantReduction IntegerLineOptimizer
variable {p r : ℕ}

def extendMon (r : ℕ) : Monomial p → Monomial (p+r)
  | .constant => .constant
  | .linear i => .linear (i.castAdd r)
  | .quadratic i j => .quadratic (i.castAdd r) (j.castAdd r)
  | .cubic i j k => .cubic (i.castAdd r) (j.castAdd r) (k.castAdd r)

def pad (r : ℕ) (f : Objective p) : Objective (p+r) :=
  f.map (fun t => (t.1,extendMon r t.2)) ++ tail p r

theorem padded_value (r : ℕ) (f : Objective p) (z : Point (p+r)) :
    evaluate (pad r f) z=evaluate f (fun i => z (i.castAdd r))+∑ j,(z (Fin.natAdd p j):ℚ)^3 := by
  rw [pad,eval_append]
  have term (u : Monomial p) : (extendMon r u).eval z=u.eval (fun i => z (i.castAdd r)) := by
    cases u <;> rfl
  have hh : evaluate (f.map (fun t => (t.1,extendMon r t.2))) z =
      evaluate f (fun i => z (i.castAdd r)) := by simp only [evaluate,List.map_map,Function.comp_def,term]
  rw [hh]; congr 1
  simp [evaluate,tail,Monomial.eval,← List.ofFn_eq_map,List.sum_ofFn,Function.comp_def,pow_succ]

theorem padded_size (r : ℕ) (f : Objective p) : (pad r f).length=f.length+r := by
  simp [pad,tail]

def project (z : Point (p+r)) : Point p := fun i => z (i.castAdd r)
def embed (r : ℕ) (x : Point p) : Point (p+r) := Fin.append x 0

theorem embed_nonneg (r : ℕ) (x : Point p) (hx : nonneg x) : nonneg (embed r x) := by
  intro i; exact Fin.addCases (fun j => by simpa [embed] using hx j) (fun j => by simp [embed]) i

theorem embed_value (r : ℕ) (f : Objective p) (x : Point p) :
    evaluate (pad r f) (embed r x)=evaluate f x := by simp [padded_value,embed]

theorem projection_le (r : ℕ) (f : Objective p) (z : Point (p+r)) (hz : nonneg z) :
    evaluate f (project z)≤ evaluate (pad r f) z := by
  rw [padded_value]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => pow_nonneg (by exact_mod_cast hz (Fin.natAdd p j)) _))

theorem threshold_iff (r : ℕ) (f : Objective p) (b : ℚ) :
    (∃ z : Point (p+r),nonneg z ∧ evaluate (pad r f) z≤b) ↔
      ∃ x : Point p,nonneg x ∧ evaluate f x≤b := by
  constructor
  · rintro ⟨z,hz,hh⟩; exact ⟨project z,fun i => hz _,(projection_le r f z hz).trans hh⟩
  · rintro ⟨x,hx,hh⟩; exact ⟨embed r x,embed_nonneg r x hx,(embed_value r f x).le.trans hh⟩

theorem orthant_rank (k : ℕ) : OneRecessionDirection.rank (orthant k)=k := by
  have h := CubicThresholdReduction.rank_exact 0 k
  let g := fun j => OneRecessionDirection.rank (orthant j)
  have H : g (0+k)=k := by
    change OneRecessionDirection.rank (orthant (0+k))=k
    simpa only [CubicThresholdReduction.domain,List.finRange_zero,List.map_nil,List.append_nil] using h
  exact (congrArg g (Nat.zero_add k).symm).trans H

end CubicRankPadding

/-! Height inequalities for stationary ends, with a finite gradient table at contact. -/
namespace CubicStationaryBounds
open CubicPolyhedra

/-- The finite difference in the axial direction of a stationary norm chart. -/
def value {k : ℕ} (c : Fin k → ℝ) (q : QuadraticForm ℝ (Fin k → ℝ))
    (A B : Fin k → (Fin k → ℝ) →ₗ[ℝ] ℝ) (l : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (R : (Fin k → ℝ) → (Fin k → ℝ) → ℝ) (t x y : Fin k → ℝ) : ℝ :=
  (∑ i,(c i*t i*(x i^2+y i^2)+2*(A i t*x i+B i t*y i)))+q t+l t+R x y

theorem axial_difference {k : ℕ} (c : Fin k → ℝ) (q : QuadraticForm ℝ (Fin k → ℝ))
    (A B : Fin k → (Fin k → ℝ) →ₗ[ℝ] ℝ) (l : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (R : (Fin k → ℝ) → (Fin k → ℝ) → ℝ) (d u v : Fin k → ℝ)
    (hq : q d=0) (hp : ∀ t,QuadraticMap.polar q t d=0)
    (hA : ∀ i,A i d = - (c i*d i*u i)) (hB : ∀ i,B i d = - (c i*d i*v i))
    (hl : l d=∑ i,c i*d i*(u i^2+v i^2)) (s : ℝ) (t x y : Fin k → ℝ) :
    value c q A B l R (t+s • d) x y-value c q A B l R t x y =
      s*∑ i,c i*d i*((x i-u i)^2+(y i-v i)^2) := by
  have qq : q (t+s • d)=q t := by
    rw [QuadraticMap.map_add (⇑q),QuadraticMap.map_smul,QuadraticMap.polar_smul_right,hq,hp]
    simp
  unfold value
  rw [qq]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_smul,hA,hB,hl,Finset.mul_sum]
  rw [show (∑ i,(c i*(t i+s*d i)*(x i^2+y i^2)+
       2*((A i t+s*(-(c i*d i*u i)))*x i+(B i t+s*(-(c i*d i*v i)))*y i))) =
       (∑ i,(c i*t i*(x i^2+y i^2)+2*(A i t*x i+B i t*y i)))+
       (∑ i,s*(c i*d i*((x i-u i)^2+(y i-v i)^2)))-(∑ i,s*(c i*d i*(u i^2+v i^2))) by
        rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring]
  ring

/-- Clearing the objective grid and the rational limiting value gives the strict gap. -/
theorem rational_gap (h z : ℤ) (b D : ℕ) (hb : 0<b) (hD : 0<D)
    (lt : (z:ℝ)/D < (h:ℝ)/b) :
    1/((b:ℝ)*D) ≤ (h:ℝ)/b-(z:ℝ)/D := by
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have hh := (div_lt_div_iff₀ hD' hb').mp lt
  have hZ : z*(b:ℤ)<h*(D:ℤ) := by exact_mod_cast hh
  have hone : 1≤h*(D:ℤ)-z*(b:ℤ) := by omega
  have hre : (1:ℝ)≤(h:ℝ)*D-(z:ℝ)*b := by exact_mod_cast hone
  apply (div_le_iff₀ (mul_pos hb' hD')).2
  convert hre using 1
  field_simp; ring

theorem subcritical_height {c T K L w gap : ℝ} (hc : 0<c) (hg : 0<gap)
    (hl : (c*T-K)*w^2-L*w ≤ -gap) :
    T ≤ (K + L^2/(4*gap))/c := by
  apply (le_div_iff₀ hc).2
  have bound : (c*T-K)*(4*gap)≤L^2 := by
    by_cases ha : 0<c*T-K
    · have hh := mul_le_mul_of_nonneg_left hl ha.le
      nlinarith only [sq_nonneg (2*(c*T-K)*w-L),hh]
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) (by positivity)).trans (sq_nonneg _)
  have hh := (le_div_iff₀ (by positivity : 0<4*gap)).mpr bound
  linarith

def pairing {n : ℕ} (d : Fin n → ℝ) (z : Point n) : ℝ := ∑ i,(z i:ℝ)*d i

noncomputable def margin {n : ℕ} (d : Fin n → ℝ) (J : ℕ) : ℝ :=
  ((boxPoints n J).map (pairing d)).foldr (fun v b => if 0<v then min v b else b) 1

theorem finite_margin (vs : List ℝ) :
    let μ := vs.foldr (fun v b => if 0<v then min v b else b) 1
    0<μ ∧ ∀ v∈vs,0<v → μ≤v := by
  induction vs with
  | nil => simp
  | cons a vs ih =>
    dsimp only [List.foldr_cons] at *
    split <;> rename_i h
    · refine ⟨lt_min h ih.1,?_⟩
      intro v hv hp
      rcases List.mem_cons.mp hv with rfl|hv
      · exact min_le_left .. 
      · exact (min_le_right ..).trans (ih.2 v hv hp)
    · refine ⟨ih.1,?_⟩
      intro v hv hp
      rcases List.mem_cons.mp hv with rfl|hv
      · exact False.elim (h hp)
      · exact ih.2 v hv hp

theorem margin_spec {n : ℕ} (d : Fin n → ℝ) (J : ℕ) :
    0 < margin d J ∧ ∀ g : Point n,(∀ i,|g i|≤(J:ℤ)) → 0<pairing d g → margin d J≤pairing d g := by
  have h := finite_margin ((boxPoints n J).map (pairing d))
  exact ⟨h.1,fun g hg => h.2 _ (List.mem_map.mpr ⟨g,(boxPoints_spec g).2 hg,rfl⟩)⟩

/-- The sole exception to the cutoff has every transverse coordinate exactly centered. -/
theorem contact_alternative {n k : ℕ} (d : Fin n → ℝ) (J : ℕ) (g : Point n)
    (hg : ∀ i,|g i|≤(J:ℤ)) (a x y : Fin k → ℝ) (ha : ∀ i,0<a i)
    (T W : ℝ) (he : pairing d g=∑ i,a i*(x i^2+y i^2))
    (hw : ∀ i,T^2*(x i^2+y i^2)≤W^2) :
    (∀ i,x i=0 ∧ y i=0) ∨ T^2≤W^2*(∑ i,a i)/margin d J := by
  by_cases hz : ∀ i,x i=0 ∧ y i=0
  · exact Or.inl hz
  right
  have pos : 0<pairing d g := by
    rw [he]
    apply Finset.sum_pos'
    · intro i _; exact mul_nonneg (ha i).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    · push_neg at hz
      obtain ⟨i,hi⟩ := hz
      have hi' : x i≠0 ∨ y i≠0 := by tauto
      refine ⟨i,Finset.mem_univ _,mul_pos (ha i) ?_⟩
      rcases hi' with h|h <;> nlinarith [sq_pos_of_ne_zero h,sq_nonneg (x i),sq_nonneg (y i)]
  have hM := margin_spec d J
  have hlow := mul_le_mul_of_nonneg_left (hM.2 g hg pos) (sq_nonneg T)
  have high : T^2*pairing d g≤W^2*(∑ i,a i) := by
    rw [he,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    nlinarith only [mul_le_mul_of_nonneg_left (hw i) (ha i).le]
  apply (le_div_iff₀ hM.1).mpr
  exact hlow.trans high

end CubicStationaryBounds

/-! A rank-five application through the original-data entry point. The cubic
core is oblique and the quadratic terms couple it to the remaining variables. -/
namespace CubicRankFiveExample
open CubicPolyhedra CubicEssentialMinimum CubicEssentialForms TernarySlices
open IntegerLineOptimizer RationalProjection

def core : Objective 5 :=
  [(1,.cubic 0 0 0),(3,.cubic 0 0 3),(3,.cubic 0 3 3),(1,.cubic 3 3 3),
   (1,.cubic 1 1 1),(1,.cubic 2 2 2)]

def lower : Objective 5 :=
  [(1,.quadratic 3 3),(-2,.quadratic 3 0),(1,.quadratic 0 0),
   (1,.quadratic 4 4),(-2,.quadratic 4 1),(1,.quadratic 1 1),
   (-6,.linear 4),(6,.linear 1),(9,.constant)]

def obj := core++lower
def coord : Space 5 →ₗ[ℚ] Space 3 where
  toFun x := ![x 0+x 3,x 1,x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp [mul_add]

theorem factorization : Factors 3 obj := by
  refine ⟨coord,fun u => u 0^3+u 1^3+u 2^3,lower,by intro t ht; simp [lower] at ht; rcases ht with h|h|h|h|h|h|h|h|h <;> subst t <;> trivial,?_⟩
  intro x
  rw [obj,CubicOrthantReduction.eval_append]; congr 1
  simp [core,evaluate,Monomial.eval,coord,rational]; ring

theorem value (x : Point 5) : evaluate obj x =
    ((x 0:ℚ)+x 3)^3+(x 1:ℚ)^3+(x 2:ℚ)^3+
    ((x 3:ℚ)-x 0)^2+((x 4:ℚ)-x 1-3)^2 := by
  simp [obj,core,lower,evaluate,Monomial.eval]; ring

def center : Point 5 := ![0,0,0,0,3]

attribute [local irreducible] CubicEssentialMinimum.solve

set_option maxHeartbeats 800000 in
theorem attained : ∃ w,CubicEssentialMinimum.solve obj (orthant 5)=.minimum w ∧ evaluate obj w=0 := by
  let A := orthant 5
  have H := CubicEssentialMinimum.solve_correct obj A (charts_of_factors obj A factorization)
  have hnn : nonneg center := by intro i; fin_cases i <;> decide
  have hc : inPoly A (rational center) := (orthant_spec center).2 hnn
  have val : evaluate obj center=0 := by rw [value]; change ((0:ℚ)+0)^3+0^3+0^3+(0-0)^2+(3-0-3)^2=0; norm_num
  have pos (x : Point 5) (hx : inPoly A (rational x)) : 0≤evaluate obj x := by
    have hn := (orthant_spec x).1 hx
    have nn (i : Fin 5) : (0:ℚ)≤x i := by exact_mod_cast hn i
    rw [value]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (pow_nonneg (add_nonneg (nn 0) (nn 3)) _) (pow_nonneg (nn 1) _)) (pow_nonneg (nn 2) _)) (sq_nonneg _)) (sq_nonneg _)
  cases he : CubicEssentialMinimum.solve obj A with
  | empty => rw [he] at H; exact False.elim (H _ hc)
  | unbounded =>
    rw [he] at H
    obtain ⟨x,hx,hl⟩ := H 0
    exact False.elim ((not_lt_of_ge (pos x hx)) hl)
  | minimum w =>
    rw [he] at H
    exact ⟨w,rfl,le_antisymm ((H.2 _ hc).trans val.le) (pos _ H.1)⟩

end CubicRankFiveExample

/-! Scale cancellation and the number of layers in successive-squares norm certificates. -/
namespace CubicBalancedHeights

/-- s is the absolute real conjugate; w is the squared complex modulus. -/
def Balanced (B v s w : ℝ) := v/B^2 ≤ s ∧ s≤B*v ∧ 1/(B*v)≤w ∧ w≤B^2/v

theorem ratio (B v s w s' w' : ℝ) (hB : 1≤B) (hv : 0<v)
    (old : Balanced B v s w) (next : Balanced B (v^2) s' w') :
    s'/s^2≤B^5 ∧ w'/w^2≤B^4 := by
  have hp : 0<B := by linarith
  obtain ⟨slo,_,wlo,_⟩ := old
  obtain ⟨_,shi,_,whi⟩ := next
  have hs : 0<s := (div_pos hv (sq_pos_of_pos hp)).trans_le slo
  have hw : 0<w := (one_div_pos.mpr (mul_pos hp hv)).trans_le wlo
  have h₁ := (div_le_iff₀ (sq_pos_of_pos hp)).1 slo
  have h₂ := (div_le_iff₀ (mul_pos hp hv)).1 wlo
  constructor
  · apply (div_le_iff₀ (sq_pos_of_pos hs)).2
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le h₁ 2) hp.le
    nlinarith only [shi,H]
  · apply (div_le_iff₀ (sq_pos_of_pos hw)).2
    have H := (le_div_iff₀ (sq_pos_of_pos hv)).1 whi
    have J := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h₂ 2) (sq_nonneg B)
    apply le_of_mul_le_mul_right (a:=v^2) _ (sq_pos_of_pos hv)
    nlinarith only [H,J]

/-- The real conjugate of a normalized witness can be doubly exponential. -/
theorem schedule (V : ℝ) (S : ℕ) (hv : 1≤V) (hlog : Real.log V ≤ 2^S) :
    ∃ v : ℕ → ℝ, v S=V ∧ 1≤v 0 ∧ v 0≤Real.exp 1 ∧
      (∀ i,1≤v i) ∧ ∀ i,v (i+1)=(v i)^2 := by
  let v := fun i : ℕ => Real.exp (Real.log V*(2:ℝ)^i/(2:ℝ)^S)
  have hV : 0<V := zero_lt_one.trans_le hv
  have hD : 0<(2:ℝ)^S := by positivity
  have hn := Real.log_nonneg hv
  have lo (i : ℕ) : 1≤v i := Real.one_le_exp (by positivity)
  refine ⟨v,?_,lo 0,?_,lo,?_⟩
  · simp [v,hD.ne',Real.exp_log hV]
  · apply Real.exp_le_exp.mpr
    simpa using (div_le_one hD).mpr hlog
  · intro i
    dsimp [v]
    rw [pow_two,← Real.exp_add,pow_succ]
    congr 1; ring
end CubicBalancedHeights

/-! A represented value always produces an accepting dense certificate for the
original verifier, for every monic cubic relation and every integral coset. -/
namespace CubicNormCompleteness
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicCertificateChain
def mult (a b c : ℤ) (z : Vec) : Mat := columns (·+·) (·*·) a b c z

set_option maxHeartbeats 3000000 in
theorem mult_mul (a b c : ℤ) (z x : Vec) :
    mult a b c ((mult a b c z).mulVec x)=mult a b c z * mult a b c x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mult,columns,Matrix.mulVec,Matrix.mul_apply,dotProduct,Fin.sum_univ_three] <;> ring

theorem norm_mul (a b c : ℤ) (z x : Vec) :
    (orderNorm a b c).val ((mult a b c z).mulVec x)=
      (orderNorm a b c).val z*(orderNorm a b c).val x := by
  simp only [orderNorm_val]
  change (mult a b c ((mult a b c z).mulVec x)).det = (mult a b c z).det*(mult a b c x).det
  rw [mult_mul,Matrix.det_mul]

theorem linear_val (v x : Vec) : (form linears v).val x=dotProduct v x := by
  change v 0*((x 0*1)*(1*1))+(v 1*(1*((x 1*1)*1))+(v 2*(1*(1*(x 2*1)))+0))=_
  simp [dotProduct,Fin.sum_univ_three]; ring

theorem read_matrix (M : Mat) (x : Vec) :
    applyMap (fun i => form linears (M i)) x = M.mulVec x := by
  ext i; exact linear_val (M i) x

theorem norm_seed (a b c : ℤ) : (orderNorm a b c).val seed=1 := by
  rw [orderNorm_val,Matrix.det_fin_three]
  simp [columns,seed]

theorem at_seed (a b c : ℤ) (z : Vec) : (mult a b c z).mulVec seed=z := by
  ext i; fin_cases i <;> simp [mult,columns,seed,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem dense_complete (a b c : ℤ) (A : Mat) (off : Vec) (T : ℤ) (y : Vec)
    (pos : 0<(orderNorm a b c).val (off+A.mulVec y)) (cap : (orderNorm a b c).val (off+A.mulVec y)≤T) :
    ∃ d : Dense, d.steps=[] ∧ d.value=(orderNorm a b c).val (off+A.mulVec y) ∧ test a b c A off T d=true := by
  let z := off+A.mulVec y
  let N := orderNorm a b c
  let M := mult a b c z
  let B : Map3 := fun i => form linears (M i)
  have terminal (x : Vec) : N.val (applyMap B x)=N.val z*(lastForm N []).val x := by
    rw [show applyMap B x=M.mulVec x from read_matrix M x]; exact norm_mul .. 
  have h := accepts_iff_in_coset N A off T (N.val z) [] B (norm_seed a b c) trivial pos cap terminal
  have reach : ∃ u : Vec, applyMap B (expandPoint seed [])=off+A.mulVec u := by
    refine ⟨y,?_⟩
    exact (read_matrix M seed).trans (at_seed a b c z)
  obtain ⟨lift,hl⟩ := h.mpr reach
  exact ⟨⟨[],M,N.val z,lift⟩,rfl,rfl,hl⟩

theorem test_iff (a b c : ℤ) (A : Mat) (off : Vec) (T : ℤ) :
    (∃ d : Dense,test a b c A off T d=true) ↔
    ∃ y : Vec, 0<(orderNorm a b c).val (off+A.mulVec y) ∧ (orderNorm a b c).val (off+A.mulVec y)≤T := by
  constructor
  · rintro ⟨d,hd⟩; exact verify_sound hd
  · rintro ⟨y,hy,hT⟩
    obtain ⟨d,_,_,hd⟩ := dense_complete a b c A off T y hy hT
    exact ⟨d,hd⟩

end CubicNormCompleteness

/-! Bounded triangular generators for every lattice containing m times the
ambient integer lattice. This gives polynomially many principal-ideal states in degree three. -/
namespace CubicSmallLatticeBases
abbrev V (n : ℕ) := Fin n → ℤ
variable {n : ℕ}

def firstZero (i : Fin n) (x : V n) := ∀ j,j < i → x j=0
def axis (i : Fin n) : V n := fun j => if j=i then 1 else 0

theorem pivot (G : AddSubgroup (V n)) (m : ℕ) (hm : 0 < m)
    (full : ∀ x : V n,(m:ℤ) • x ∈ G) (i : Fin n) :
    ∃ u : V n, u∈G ∧ firstZero i u ∧ 0 < u i ∧
      (∀ j,0 ≤ u j ∧ u j ≤ m) ∧ ∀ x∈G,firstZero i x → u i ∣ x i := by
  let P := fun k : ℕ => 0 < k ∧ ∃ x∈G, firstZero i x ∧ x i=(k:ℤ)
  classical
  have pm : P m := by
    refine ⟨hm,(m:ℤ) • axis i,full _,fun j hj => ?_,?_⟩
    · simp [axis,ne_of_lt hj]
    · simp [axis]
  have existsN : ∃ k,P k := ⟨m,pm⟩
  let a := Nat.find existsN
  obtain ⟨ha,x,hx,hfirst,hdiag⟩ := Nat.find_spec existsN
  have hpos : (0:ℤ) < a := by exact_mod_cast ha
  have ham : a ≤ m := Nat.find_min' existsN pm
  let quot : V n := fun j => if i < j then x j/(m:ℤ) else 0
  let u : V n := x-(m:ℤ) • quot
  have ug : u∈G := G.sub_mem hx (full _)
  have ue (j : Fin n) : u j=if i < j then x j%(m:ℤ) else x j := by
    dsimp [u,quot]
    split <;> simp_all [Int.emod_def,mul_comm]
  have ui : u i=(a:ℤ) := by simpa only [ue,lt_irrefl,if_false] using hdiag
  have uf : firstZero i u := by intro j hj; rw [ue,if_neg (not_lt_of_ge hj.le),hfirst j hj]
  refine ⟨u,ug,uf,ui ▸ hpos,?_,?_⟩
  · intro j
    rcases lt_trichotomy j i with h|rfl|h
    · rw [uf j h]; exact ⟨le_rfl,Nat.cast_nonneg _⟩
    · rw [ui]; exact ⟨hpos.le,by exact_mod_cast ham⟩
    · rw [ue,if_pos h]
      exact ⟨Int.emod_nonneg _ (by exact_mod_cast hm.ne'),(Int.emod_lt_of_pos _ (by exact_mod_cast hm)).le⟩
  · intro z hz hf
    rw [ui]
    apply Int.dvd_of_emod_eq_zero
    let r := z i%(a:ℤ)
    have hr : 0 ≤ r := Int.emod_nonneg _ hpos.ne'
    have hr' : r < a := Int.emod_lt_of_pos _ hpos
    by_contra hn
    have hnn : 0 < r := lt_of_le_of_ne hr (Ne.symm hn)
    let w := z-(z i/(a:ℤ)) • u
    have hw : w∈G := G.sub_mem hz (G.zsmul_mem ug _)
    have hwf : firstZero i w := by intro j hj; simp [w,hf j hj,uf j hj]
    have hwi : w i=r := by simp [w,r,ui,Int.emod_def,mul_comm]
    have eqn : (r.toNat:ℤ)=r := Int.toNat_of_nonneg hr
    have pr : P r.toNat := ⟨by omega,w,hw,hwf,hwi.trans eqn.symm⟩
    have hh : a ≤ r.toNat := Nat.find_min' existsN pr
    omega

/-- The columns generate the entire subgroup, with a bounded triangular basis. -/
theorem small_basis (G : AddSubgroup (V n)) (m : ℕ) (hm : 0 < m)
    (full : ∀ x : V n,(m:ℤ) • x∈G) :
    ∃ U : Fin n → V n, (∀ i j,0 ≤ U i j ∧ U i j ≤ m) ∧
      (∀ i,firstZero i (U i) ∧ 0 < U i i) ∧
      G=AddSubgroup.closure (Set.range U) := by
  choose U memU before pos size divides using pivot G m hm full
  let H := AddSubgroup.closure (Set.range U)
  have inH (i : Fin n) : U i∈H := AddSubgroup.subset_closure ⟨i,rfl⟩
  have descend (k : ℕ) (hk : k ≤ n) (z : V n) (hz : z∈G) (zero : ∀ i : Fin n,i.val < k → z i=0) : z∈H := by
    induction rem : n-k generalizing k z with
    | zero =>
      have he : z=0 := by ext i; exact zero i (by omega)
      rw [he]; exact H.zero_mem
    | succ r ih =>
      have lt : k < n := by omega
      let i : Fin n := ⟨k,lt⟩
      have hf : firstZero i z := fun j hj => zero j hj
      obtain ⟨q,hq⟩ := divides i z hz hf
      let w := z-q • U i
      have hw : w∈G := G.sub_mem hz (G.zsmul_mem (memU i) _)
      have zw (j : Fin n) (hj : j.val < k+1) : w j=0 := by
        by_cases he : j.val=k
        · have eq : j=i := Fin.ext he
          subst j; simp [w,hq,mul_comm]
        · have hl : j < i := by change j.val < k; omega
          simp [w,zero j hl,before i j hl]
      have hh := ih (k+1) (by omega) w hw zw (by omega)
      exact sub_add_cancel z (q • U i) ▸ H.add_mem hh (H.zsmul_mem (inH i) _)
  refine ⟨U,size,fun i => ⟨before i,pos i⟩,le_antisymm (fun z hz => descend 0 (Nat.zero_le _) z hz (by simp)) ?_⟩
  apply (AddSubgroup.closure_le G).mpr
  rintro _ ⟨i,rfl⟩; exact memU i

theorem finite_states (H : ℕ) (G : ℕ → AddSubgroup (V n))
    (data : ∀ j,∃ m : ℕ,0 < m ∧ m ≤ H ∧ ∀ x : V n,(m:ℤ) • x∈G j) :
    ∃ i j : ℕ,i < j ∧ j ≤ (H+1)^(n*n) ∧ G i=G j := by
  classical
  choose m hm cap full using data
  choose U size tri eq using fun i => small_basis (G i) (m i) (hm i) (full i)
  let state (k : ℕ) : Fin n → Fin n → Fin (H+1) := fun i j =>
    ⟨(U k i j).toNat,by have h := size k i j; have hh := cap k; omega⟩
  obtain ⟨a,b,ab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card (Fin n → Fin n → Fin (H+1))+1) => state k) (by simp)
  have same (i j : ℕ) (hs : state i=state j) : G i=G j := by
    have hu : U i=U j := by
      ext k l
      have h := congrArg Fin.val (congrFun (congrFun hs k) l)
      change (U i k l).toNat=(U j k l).toNat at h
      have hi := (size i k l).1; have hj := (size j k l).1
      omega
    rw [eq i,eq j,hu]
  have card : Fintype.card (Fin n → Fin n → Fin (H+1))=(H+1)^(n*n) := by
    simp [pow_mul]
  rcases lt_or_gt_of_ne ab with h|h
  · exact ⟨a,b,h,card ▸ Nat.le_of_lt_succ b.isLt,same _ _ he⟩
  · exact ⟨b,a,h,card ▸ Nat.le_of_lt_succ a.isLt,same _ _ he.symm⟩
end CubicSmallLatticeBases

namespace CubicPrincipalStates
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicNormCompleteness
def lattice (M : Mat) : AddSubgroup Vec := (LinearMap.range M.mulVecLin).toAddSubgroup

theorem det_multiples (M : Mat) (x : Vec) : M.det • x∈lattice M := by
  refine ⟨M.adjugate.mulVec x,?_⟩
  change M.mulVec (M.adjugate.mulVec x)=_
  rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]

theorem repeated_ideal (a b c : ℤ) (H : ℕ) (η : ℕ → Vec)
    (pos : ∀ j,0<(orderNorm a b c).val (η j)) (bound : ∀ j,(orderNorm a b c).val (η j)≤H) :
    ∃ i j : ℕ,i<j ∧ j≤(H+1)^9 ∧ lattice (mult a b c (η i))=lattice (mult a b c (η j)) := by
  apply CubicSmallLatticeBases.finite_states (n:=3) H (fun j => lattice (mult a b c (η j)))
  intro j
  let N := (orderNorm a b c).val (η j)
  have h := pos j
  have eq : (N.toNat:ℤ)=N := Int.toNat_of_nonneg h.le
  refine ⟨N.toNat,by omega,by have := bound j; omega,?_⟩
  intro x; rw [eq]; change (orderNorm a b c).val (η j) • x∈_
  rw [orderNorm_val]; exact det_multiples (mult a b c (η j)) x

def realValue (θ : ℝ) (x : Vec) : ℝ := x 0+θ*x 1+θ^2*x 2

theorem real_product (a b c : ℤ) (θ : ℝ) (root : θ^3=a+b*θ+c*θ^2) (u x : Vec) :
    realValue θ ((mult a b c u).mulVec x)=realValue θ u*realValue θ x := by
  have fourth : θ^4=θ*(a+b*θ+c*θ^2) := by rw [←root]; ring
  simp [realValue,mult,columns,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring_nf
  rw [fourth]
  ring_nf
  simp only [root]
  ring

theorem unit_from_collision (a b c : ℤ) (x y : Vec)
    (hx : 0<(orderNorm a b c).val x) (hy : 0<(orderNorm a b c).val y)
    (hI : lattice (mult a b c x)=lattice (mult a b c y)) :
    ∃ u : Vec,(mult a b c x).mulVec u=y ∧ (orderNorm a b c).val u=1 := by
  have mem (z : Vec) : z∈lattice (mult a b c z) := ⟨seed,at_seed a b c z⟩
  obtain ⟨u,hu⟩ := (hI.symm ▸ mem y : y∈lattice (mult a b c x))
  obtain ⟨v,hv⟩ := (hI ▸ mem x : x∈lattice (mult a b c y))
  change (mult a b c x).mulVec u=y at hu
  change (mult a b c y).mulVec v=x at hv
  have A := norm_mul a b c x u
  have B := norm_mul a b c y v
  rw [hu] at A; rw [hv] at B
  have pu : 0<(orderNorm a b c).val u := pos_of_mul_pos_right (A ▸ hy) hx.le
  have pv : 0<(orderNorm a b c).val v := pos_of_mul_pos_right (B ▸ hx) hy.le
  refine ⟨u,hu,?_⟩
  have he : (orderNorm a b c).val u * (orderNorm a b c).val v=1 := by
    apply mul_left_cancel₀ hx.ne'
    rw [←mul_assoc,←A,←B,mul_one]
  exact le_antisymm (by nlinarith only [he,mul_nonneg pu.le (sub_nonneg.mpr (show 1≤(orderNorm a b c).val v from pv))]) pu

/-- A bounded-norm scale sequence supplies a small-index collision and an
actual integral norm-one multiplier in the input's power basis. -/
theorem expanding_unit (a b c : ℤ) (θ : ℝ) (root : θ^3=a+b*θ+c*θ^2)
    (H : ℕ) (η : ℕ → Vec) (pos : ∀ j,0<(orderNorm a b c).val (η j))
    (bound : ∀ j,(orderNorm a b c).val (η j)≤H) (posR : ∀ i,0<realValue θ (η i))
    (D : ℝ) (sep : ∀ i j,i<j → 2*realValue θ (η i)≤realValue θ (η j))
    (upper : ∀ i j,i<j → j≤(H+1)^9 → realValue θ (η j)≤D*realValue θ (η i)) :
    ∃ u : Vec,(orderNorm a b c).val u=1 ∧ 2≤realValue θ u ∧ realValue θ u≤D := by
  obtain ⟨i,j,hij,hj,hI⟩ := repeated_ideal a b c H η pos bound
  obtain ⟨u,hu,hn⟩ := unit_from_collision a b c _ _ (pos i) (pos j) hI
  have he := real_product a b c θ root (η i) u
  rw [hu] at he
  have h₁ := sep i j hij
  have h₂ := upper i j hij hj
  rw [he,mul_comm (realValue θ (η i))] at h₁ h₂
  exact ⟨u,hn,le_of_mul_le_mul_right h₁ (posR i),le_of_mul_le_mul_right h₂ (posR i)⟩

end CubicPrincipalStates

namespace CubicResiduePeriod
open Matrix IntegralUnitPeriod Function

theorem period_le {n : ℕ} (U : (Mat n)ˣ) (D : ℕ) (hD : 0 < D) (c : Vec n) :
    ∃ m : ℕ,0 < m ∧ m ≤ D^n ∧ fixes (U:Mat n) D c m := by
  letI : NeZero D := ⟨hD.ne'⟩
  let φ : Mat n →+* Matrix (Fin n) (Fin n) (ZMod D) := (Int.castRingHom (ZMod D)).mapMatrix
  let W := Units.map φ.toMonoidHom U
  let F := (W.val).mulVec
  let x : Fin n → ZMod D := fun i => c i
  have inj : Function.Injective F := by
    intro y z he
    have := congrArg (W.inv.mulVec) he
    simpa only [F,mulVec_mulVec,W.inv_val,one_mulVec] using this
  have hp : x∈periodicPts F := by rw [injective_iff_periodicPts_eq_univ.mp inj]; trivial
  let m := minimalPeriod F x
  have fix : (W.val^m).mulVec x=x := by
    have eq (k : ℕ) : (W.val^k).mulVec x=F^[k] x := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ',← mulVec_mulVec,ih,Function.iterate_succ_apply']
    exact (eq m).trans (isPeriodicPt_minimalPeriod F x)
  refine ⟨m,minimalPeriod_pos_of_mem_periodicPts hp,?_,?_⟩
  · simpa [m,x] using (minimalPeriod_le_card (f:=F) (x:=x))
  · intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).1
    rw [Int.cast_sub,sub_eq_zero]
    have spec : (Int.castRingHom (ZMod D)) (((U:Mat n)^m).mulVec c i)=
        (φ ((U:Mat n)^m)).mulVec x i := by
      simp [φ,x,Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply]
    change (Int.castRingHom (ZMod D)) _ = _
    rw [spec,map_pow]; exact congrFun fix i
end CubicResiduePeriod

namespace CubicMinkowskiBalance
open CubicCertificateBounds CubicBalancedHeights MeasureTheory

noncomputable def coords (e : Basis (Fin 3) ℝ Triple) (z : Fin 3 → ℤ) : Triple := ∑ i,z i • e i

theorem box_point (e : Basis (Fin 3) ℝ Triple) (B t : ℝ) (hB : 0<B) (ht : 0<t)
    (cov : |(Matrix.of e).det|<B^3) :
    ∃ z : Fin 3 → ℤ,z≠0 ∧ ∀ j,|coords e z j|≤radii B t j := by
  let L := (Submodule.span ℤ (Set.range e)).toAddSubgroup
  letI : Countable L := inferInstanceAs (Countable (Submodule.span ℤ (Set.range e)))
  have vol : volume (ZSpan.fundamentalDomain e)*8<ENNReal.ofReal (8*B^3) := by
    rw [ZSpan.volume_fundamentalDomain,← ENNReal.ofReal_ofNat (n:=8),← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr
    linarith
  obtain ⟨x,hx,hh⟩ := minkowski_at_every_scale L (ZSpan.isAddFundamentalDomain' e volume) hB.le vol t ht
  obtain ⟨z,hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp x.property
  refine ⟨z,?_,fun j => ?_⟩
  · rintro rfl; simp at hz; exact hx (Subtype.ext hz.symm)
  · change |(∑ i,z i • e i) j| ≤ _
    rw [hz]; exact hh j

def imagSq (x : Triple) : ℝ := x 1^2+x 2^2

theorem balanced_point (e : Basis (Fin 3) ℝ Triple) (B v : ℝ) (hB : 1≤B) (hv : 0<v)
    (cov : |(Matrix.of e).det|<B^3) (normLower : ∀ z : Fin 3 → ℤ,z≠0 →
      1≤|coords e z 0| *imagSq (coords e z)) :
    ∃ z : Fin 3 → ℤ, z≠0 ∧ 0<coords e z 0 ∧
      Balanced (2*B) v (coords e z 0) (imagSq (coords e z)) ∧
      1≤coords e z 0*imagSq (coords e z) ∧ coords e z 0*imagSq (coords e z)≤(2*B)^3 := by
  let t := Real.sqrt v
  have ht : 0<t := Real.sqrt_pos.mpr hv
  have hpow : t^2=v := Real.sq_sqrt hv.le
  obtain ⟨u,hu,h⟩ := box_point e B t (by linarith) ht cov
  have neg (z : Fin 3 → ℤ) : coords e (-z) = -coords e z := by simp [coords,Finset.sum_neg_distrib]
  have oriented : ∃ z : Fin 3 → ℤ,z≠0 ∧ 0≤coords e z 0 ∧ ∀ j,|coords e z j|≤radii B t j := by
    by_cases pos : 0≤coords e u 0
    · exact ⟨u,hu,pos,h⟩
    · refine ⟨-u,neg_ne_zero.mpr hu,?_,?_⟩
      · rw [neg]; exact neg_nonneg.mpr (le_of_not_ge pos)
      · intro j; simpa [neg] using h j
  obtain ⟨z,hz,hs,hh⟩ := oriented
  let x := coords e z
  let w := imagSq x
  have hn : 1≤x 0*w := by simpa [x,w,abs_of_nonneg hs] using normLower z hz
  have hs' : x 0≤B*v := by have a := hh 0; simpa [radii,x,hpow,abs_of_nonneg hs] using a
  have component (i : Fin 3) (hh' : |x i|≤B/t) : x i^2≤(B/t)^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x i)) hh' 2
  have h1 := component 1 (by simpa [x,radii] using hh 1)
  have h2 := component 2 (by simpa [x,radii] using hh 2)
  have hw : 0≤w := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have upper : w≤(2*B)^2/v := by
    rw [←hpow,←div_pow]
    change x 1^2+x 2^2≤_
    have eq : (2*B)/t=2*(B/t) := by ring
    rw [eq]; nlinarith [sq_nonneg (B/t)]
  have smax : x 0≤(2*B)*v := hs'.trans (by nlinarith [mul_nonneg (by linarith : 0≤B) hv.le])
  obtain ⟨a,b,c⟩ := balanced_from_norm (by linarith : 0<2*B) hv hs hw hn smax upper
  exact ⟨z,hz,(div_pos hv (sq_pos_of_pos (by linarith : 0<2*B))).trans_le a,⟨a,smax,b,upper⟩,hn,c⟩
end CubicMinkowskiBalance

/-! Exact recovery of the coefficients used by the existing verifier from
bounded evaluations; the interpolation grids have coordinates in {-1,0,1}. -/
namespace CubicDenseHeights
open CubicDenseCertificates CubicNormCertificates

theorem cubic_eval (v : Fin 10 → ℤ) (x : Vec) : (form cubics v).val x=v 0*(x 0)^3+v 1*(x 0)^2*(x 1)^1+v 2*(x 0)^2*(x 2)^1+v 3*(x 0)^1*(x 1)^2+v 4*(x 0)^1*(x 1)^1*(x 2)^1+v 5*(x 0)^1*(x 2)^2+v 6*(x 1)^3+v 7*(x 1)^2*(x 2)^1+v 8*(x 1)^1*(x 2)^2+v 9*(x 2)^3 := by
  change (v 0*((x 0*(x 0*(x 0*(1))))*((1)*(1)))+(v 1*((x 0*(x 0*(1)))*((x 1*(1))*(1)))+(v 2*((x 0*(x 0*(1)))*((1)*(x 2*(1))))+(v 3*((x 0*(1))*((x 1*(x 1*(1)))*(1)))+(v 4*((x 0*(1))*((x 1*(1))*(x 2*(1))))+(v 5*((x 0*(1))*((1)*(x 2*(x 2*(1)))))+(v 6*((1)*((x 1*(x 1*(x 1*(1))))*(1)))+(v 7*((1)*((x 1*(x 1*(1)))*(x 2*(1))))+(v 8*((1)*((x 1*(1))*(x 2*(x 2*(1)))))+(v 9*((1)*((1)*(x 2*(x 2*(x 2*(1))))))+0))))))))))=_
  ring

def cubicGrid : Fin 10 → Vec := ![![1,0,0],![0,1,0],![0,0,1],![1,1,0],![1,0,1],![0,1,1],![1,-1,0],![1,0,-1],![0,1,-1],![1,1,1]]

theorem cubic_coefficients (v : Fin 10 → ℤ) (H : ℤ) (hH : 0≤H)
    (h : ∀ j,|(form cubics v).val (cubicGrid j)|≤H) : ∀ i,|v i|≤14*H := by
  have e0 : (form cubics v).val (cubicGrid 0)=(1:ℤ)*v 0 := by
    rw [cubic_eval]; change v 0*(1:ℤ)^3+v 1*(1:ℤ)^2*(0:ℤ)^1+v 2*(1:ℤ)^2*(0:ℤ)^1+v 3*(1:ℤ)^1*(0:ℤ)^2+v 4*(1:ℤ)^1*(0:ℤ)^1*(0:ℤ)^1+v 5*(1:ℤ)^1*(0:ℤ)^2+v 6*(0:ℤ)^3+v 7*(0:ℤ)^2*(0:ℤ)^1+v 8*(0:ℤ)^1*(0:ℤ)^2+v 9*(0:ℤ)^3=_; ring
  have h0 := abs_le.mp (h (0 : Fin 10)); rw [e0] at h0
  have e1 : (form cubics v).val (cubicGrid 1)=(1:ℤ)*v 6 := by
    rw [cubic_eval]; change v 0*(0:ℤ)^3+v 1*(0:ℤ)^2*(1:ℤ)^1+v 2*(0:ℤ)^2*(0:ℤ)^1+v 3*(0:ℤ)^1*(1:ℤ)^2+v 4*(0:ℤ)^1*(1:ℤ)^1*(0:ℤ)^1+v 5*(0:ℤ)^1*(0:ℤ)^2+v 6*(1:ℤ)^3+v 7*(1:ℤ)^2*(0:ℤ)^1+v 8*(1:ℤ)^1*(0:ℤ)^2+v 9*(0:ℤ)^3=_; ring
  have h1 := abs_le.mp (h (1 : Fin 10)); rw [e1] at h1
  have e2 : (form cubics v).val (cubicGrid 2)=(1:ℤ)*v 9 := by
    rw [cubic_eval]; change v 0*(0:ℤ)^3+v 1*(0:ℤ)^2*(0:ℤ)^1+v 2*(0:ℤ)^2*(1:ℤ)^1+v 3*(0:ℤ)^1*(0:ℤ)^2+v 4*(0:ℤ)^1*(0:ℤ)^1*(1:ℤ)^1+v 5*(0:ℤ)^1*(1:ℤ)^2+v 6*(0:ℤ)^3+v 7*(0:ℤ)^2*(1:ℤ)^1+v 8*(0:ℤ)^1*(1:ℤ)^2+v 9*(1:ℤ)^3=_; ring
  have h2 := abs_le.mp (h (2 : Fin 10)); rw [e2] at h2
  have e3 : (form cubics v).val (cubicGrid 3)=(1:ℤ)*v 0+(1:ℤ)*v 1+(1:ℤ)*v 3+(1:ℤ)*v 6 := by
    rw [cubic_eval]; change v 0*(1:ℤ)^3+v 1*(1:ℤ)^2*(1:ℤ)^1+v 2*(1:ℤ)^2*(0:ℤ)^1+v 3*(1:ℤ)^1*(1:ℤ)^2+v 4*(1:ℤ)^1*(1:ℤ)^1*(0:ℤ)^1+v 5*(1:ℤ)^1*(0:ℤ)^2+v 6*(1:ℤ)^3+v 7*(1:ℤ)^2*(0:ℤ)^1+v 8*(1:ℤ)^1*(0:ℤ)^2+v 9*(0:ℤ)^3=_; ring
  have h3 := abs_le.mp (h (3 : Fin 10)); rw [e3] at h3
  have e4 : (form cubics v).val (cubicGrid 4)=(1:ℤ)*v 0+(1:ℤ)*v 2+(1:ℤ)*v 5+(1:ℤ)*v 9 := by
    rw [cubic_eval]; change v 0*(1:ℤ)^3+v 1*(1:ℤ)^2*(0:ℤ)^1+v 2*(1:ℤ)^2*(1:ℤ)^1+v 3*(1:ℤ)^1*(0:ℤ)^2+v 4*(1:ℤ)^1*(0:ℤ)^1*(1:ℤ)^1+v 5*(1:ℤ)^1*(1:ℤ)^2+v 6*(0:ℤ)^3+v 7*(0:ℤ)^2*(1:ℤ)^1+v 8*(0:ℤ)^1*(1:ℤ)^2+v 9*(1:ℤ)^3=_; ring
  have h4 := abs_le.mp (h (4 : Fin 10)); rw [e4] at h4
  have e5 : (form cubics v).val (cubicGrid 5)=(1:ℤ)*v 6+(1:ℤ)*v 7+(1:ℤ)*v 8+(1:ℤ)*v 9 := by
    rw [cubic_eval]; change v 0*(0:ℤ)^3+v 1*(0:ℤ)^2*(1:ℤ)^1+v 2*(0:ℤ)^2*(1:ℤ)^1+v 3*(0:ℤ)^1*(1:ℤ)^2+v 4*(0:ℤ)^1*(1:ℤ)^1*(1:ℤ)^1+v 5*(0:ℤ)^1*(1:ℤ)^2+v 6*(1:ℤ)^3+v 7*(1:ℤ)^2*(1:ℤ)^1+v 8*(1:ℤ)^1*(1:ℤ)^2+v 9*(1:ℤ)^3=_; ring
  have h5 := abs_le.mp (h (5 : Fin 10)); rw [e5] at h5
  have e6 : (form cubics v).val (cubicGrid 6)=(1:ℤ)*v 0+(-1:ℤ)*v 1+(1:ℤ)*v 3+(-1:ℤ)*v 6 := by
    rw [cubic_eval]; change v 0*(1:ℤ)^3+v 1*(1:ℤ)^2*(-1:ℤ)^1+v 2*(1:ℤ)^2*(0:ℤ)^1+v 3*(1:ℤ)^1*(-1:ℤ)^2+v 4*(1:ℤ)^1*(-1:ℤ)^1*(0:ℤ)^1+v 5*(1:ℤ)^1*(0:ℤ)^2+v 6*(-1:ℤ)^3+v 7*(-1:ℤ)^2*(0:ℤ)^1+v 8*(-1:ℤ)^1*(0:ℤ)^2+v 9*(0:ℤ)^3=_; ring
  have h6 := abs_le.mp (h (6 : Fin 10)); rw [e6] at h6
  have e7 : (form cubics v).val (cubicGrid 7)=(1:ℤ)*v 0+(-1:ℤ)*v 2+(1:ℤ)*v 5+(-1:ℤ)*v 9 := by
    rw [cubic_eval]; change v 0*(1:ℤ)^3+v 1*(1:ℤ)^2*(0:ℤ)^1+v 2*(1:ℤ)^2*(-1:ℤ)^1+v 3*(1:ℤ)^1*(0:ℤ)^2+v 4*(1:ℤ)^1*(0:ℤ)^1*(-1:ℤ)^1+v 5*(1:ℤ)^1*(-1:ℤ)^2+v 6*(0:ℤ)^3+v 7*(0:ℤ)^2*(-1:ℤ)^1+v 8*(0:ℤ)^1*(-1:ℤ)^2+v 9*(-1:ℤ)^3=_; ring
  have h7 := abs_le.mp (h (7 : Fin 10)); rw [e7] at h7
  have e8 : (form cubics v).val (cubicGrid 8)=(1:ℤ)*v 6+(-1:ℤ)*v 7+(1:ℤ)*v 8+(-1:ℤ)*v 9 := by
    rw [cubic_eval]; change v 0*(0:ℤ)^3+v 1*(0:ℤ)^2*(1:ℤ)^1+v 2*(0:ℤ)^2*(-1:ℤ)^1+v 3*(0:ℤ)^1*(1:ℤ)^2+v 4*(0:ℤ)^1*(1:ℤ)^1*(-1:ℤ)^1+v 5*(0:ℤ)^1*(-1:ℤ)^2+v 6*(1:ℤ)^3+v 7*(1:ℤ)^2*(-1:ℤ)^1+v 8*(1:ℤ)^1*(-1:ℤ)^2+v 9*(-1:ℤ)^3=_; ring
  have h8 := abs_le.mp (h (8 : Fin 10)); rw [e8] at h8
  have e9 : (form cubics v).val (cubicGrid 9)=(1:ℤ)*v 0+(1:ℤ)*v 1+(1:ℤ)*v 2+(1:ℤ)*v 3+(1:ℤ)*v 4+(1:ℤ)*v 5+(1:ℤ)*v 6+(1:ℤ)*v 7+(1:ℤ)*v 8+(1:ℤ)*v 9 := by
    rw [cubic_eval]; change v 0*(1:ℤ)^3+v 1*(1:ℤ)^2*(1:ℤ)^1+v 2*(1:ℤ)^2*(1:ℤ)^1+v 3*(1:ℤ)^1*(1:ℤ)^2+v 4*(1:ℤ)^1*(1:ℤ)^1*(1:ℤ)^1+v 5*(1:ℤ)^1*(1:ℤ)^2+v 6*(1:ℤ)^3+v 7*(1:ℤ)^2*(1:ℤ)^1+v 8*(1:ℤ)^1*(1:ℤ)^2+v 9*(1:ℤ)^3=_; ring
  have h9 := abs_le.mp (h (9 : Fin 10)); rw [e9] at h9
  intro i; fin_cases i
  · change |v 0|≤14*H; rw [abs_le]; constructor <;> linarith only [hH,h0.1,h0.2]
  · change |v 1|≤14*H; rw [abs_le]; constructor <;> linarith only [hH,h1.1,h1.2,h3.1,h3.2,h6.1,h6.2]
  · change |v 2|≤14*H; rw [abs_le]; constructor <;> linarith only [hH,h2.1,h2.2,h4.1,h4.2,h7.1,h7.2]
  · change |v 3|≤14*H; rw [abs_le]; constructor <;> linarith only [hH,h0.1,h0.2,h3.1,h3.2,h6.1,h6.2]
  · change |v 4|≤14*H; rw [abs_le]; constructor <;> linarith only [hH,h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h9.1,h9.2]
  · change |v 5|≤14*H; rw [abs_le]; constructor <;> linarith only [hH,h0.1,h0.2,h4.1,h4.2,h7.1,h7.2]
  · change |v 6|≤14*H; rw [abs_le]; constructor <;> linarith only [hH,h1.1,h1.2]
  · change |v 7|≤14*H; rw [abs_le]; constructor <;> linarith only [hH,h2.1,h2.2,h5.1,h5.2,h8.1,h8.2]
  · change |v 8|≤14*H; rw [abs_le]; constructor <;> linarith only [hH,h1.1,h1.2,h5.1,h5.2,h8.1,h8.2]
  · change |v 9|≤14*H; rw [abs_le]; constructor <;> linarith only [hH,h2.1,h2.2]

theorem quadratic_eval (v : Fin 6 → ℤ) (x : Vec) : (form quadratics v).val x=v 0*(x 0)^2+v 1*(x 0)^1*(x 1)^1+v 2*(x 0)^1*(x 2)^1+v 3*(x 1)^2+v 4*(x 1)^1*(x 2)^1+v 5*(x 2)^2 := by
  change (v 0*((x 0*(x 0*(1)))*((1)*(1)))+(v 1*((x 0*(1))*((x 1*(1))*(1)))+(v 2*((x 0*(1))*((1)*(x 2*(1))))+(v 3*((1)*((x 1*(x 1*(1)))*(1)))+(v 4*((1)*((x 1*(1))*(x 2*(1))))+(v 5*((1)*((1)*(x 2*(x 2*(1)))))+0))))))=_
  ring

def quadraticGrid : Fin 6 → Vec := ![![1,0,0],![0,1,0],![0,0,1],![1,1,0],![1,0,1],![0,1,1]]

theorem quadratic_coefficients (v : Fin 6 → ℤ) (H : ℤ) (hH : 0≤H)
    (h : ∀ j,|(form quadratics v).val (quadraticGrid j)|≤H) : ∀ i,|v i|≤3*H := by
  have e0 : (form quadratics v).val (quadraticGrid 0)=(1:ℤ)*v 0 := by
    rw [quadratic_eval]; change v 0*(1:ℤ)^2+v 1*(1:ℤ)^1*(0:ℤ)^1+v 2*(1:ℤ)^1*(0:ℤ)^1+v 3*(0:ℤ)^2+v 4*(0:ℤ)^1*(0:ℤ)^1+v 5*(0:ℤ)^2=_; ring
  have h0 := abs_le.mp (h (0 : Fin 6)); rw [e0] at h0
  have e1 : (form quadratics v).val (quadraticGrid 1)=(1:ℤ)*v 3 := by
    rw [quadratic_eval]; change v 0*(0:ℤ)^2+v 1*(0:ℤ)^1*(1:ℤ)^1+v 2*(0:ℤ)^1*(0:ℤ)^1+v 3*(1:ℤ)^2+v 4*(1:ℤ)^1*(0:ℤ)^1+v 5*(0:ℤ)^2=_; ring
  have h1 := abs_le.mp (h (1 : Fin 6)); rw [e1] at h1
  have e2 : (form quadratics v).val (quadraticGrid 2)=(1:ℤ)*v 5 := by
    rw [quadratic_eval]; change v 0*(0:ℤ)^2+v 1*(0:ℤ)^1*(0:ℤ)^1+v 2*(0:ℤ)^1*(1:ℤ)^1+v 3*(0:ℤ)^2+v 4*(0:ℤ)^1*(1:ℤ)^1+v 5*(1:ℤ)^2=_; ring
  have h2 := abs_le.mp (h (2 : Fin 6)); rw [e2] at h2
  have e3 : (form quadratics v).val (quadraticGrid 3)=(1:ℤ)*v 0+(1:ℤ)*v 1+(1:ℤ)*v 3 := by
    rw [quadratic_eval]; change v 0*(1:ℤ)^2+v 1*(1:ℤ)^1*(1:ℤ)^1+v 2*(1:ℤ)^1*(0:ℤ)^1+v 3*(1:ℤ)^2+v 4*(1:ℤ)^1*(0:ℤ)^1+v 5*(0:ℤ)^2=_; ring
  have h3 := abs_le.mp (h (3 : Fin 6)); rw [e3] at h3
  have e4 : (form quadratics v).val (quadraticGrid 4)=(1:ℤ)*v 0+(1:ℤ)*v 2+(1:ℤ)*v 5 := by
    rw [quadratic_eval]; change v 0*(1:ℤ)^2+v 1*(1:ℤ)^1*(0:ℤ)^1+v 2*(1:ℤ)^1*(1:ℤ)^1+v 3*(0:ℤ)^2+v 4*(0:ℤ)^1*(1:ℤ)^1+v 5*(1:ℤ)^2=_; ring
  have h4 := abs_le.mp (h (4 : Fin 6)); rw [e4] at h4
  have e5 : (form quadratics v).val (quadraticGrid 5)=(1:ℤ)*v 3+(1:ℤ)*v 4+(1:ℤ)*v 5 := by
    rw [quadratic_eval]; change v 0*(0:ℤ)^2+v 1*(0:ℤ)^1*(1:ℤ)^1+v 2*(0:ℤ)^1*(1:ℤ)^1+v 3*(1:ℤ)^2+v 4*(1:ℤ)^1*(1:ℤ)^1+v 5*(1:ℤ)^2=_; ring
  have h5 := abs_le.mp (h (5 : Fin 6)); rw [e5] at h5
  intro i; fin_cases i
  · change |v 0|≤3*H; rw [abs_le]; constructor <;> linarith only [hH,h0.1,h0.2]
  · change |v 1|≤3*H; rw [abs_le]; constructor <;> linarith only [hH,h0.1,h0.2,h1.1,h1.2,h3.1,h3.2]
  · change |v 2|≤3*H; rw [abs_le]; constructor <;> linarith only [hH,h0.1,h0.2,h2.1,h2.2,h4.1,h4.2]
  · change |v 3|≤3*H; rw [abs_le]; constructor <;> linarith only [hH,h1.1,h1.2]
  · change |v 4|≤3*H; rw [abs_le]; constructor <;> linarith only [hH,h1.1,h1.2,h2.1,h2.2,h5.1,h5.2]
  · change |v 5|≤3*H; rw [abs_le]; constructor <;> linarith only [hH,h2.1,h2.2]

end CubicDenseHeights

namespace CubicIdealHeights
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicNormCompleteness
open CubicDenseHeights
def Small (X : ℤ) (x : Vec) := ∀ i,|x i|≤X
def SmallMat (X : ℤ) (M : Mat) := ∀ i j,|M i j|≤X

theorem mulVec_small {A X : ℤ} (ha : 0≤A) (hx : 0≤X) {M : Mat} (hM : SmallMat A M) {v : Vec} (hv : Small X v) :
    Small (3*A*X) (M.mulVec v) := by
  intro i
  have h (j : Fin 3) : |M i j*v j|≤A*X := by
    rw [abs_mul]; exact mul_le_mul (hM i j) (hv j) (abs_nonneg _) ha
  change |∑ j,M i j*v j|≤_
  calc
    _ ≤ ∑ j,|M i j*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3,A*X := Finset.sum_le_sum (fun j _ => h j)
    _ = _ := by simp; ring

theorem columns_small {a b c B X : ℤ} (hB : 1≤B) (hX : 0≤X)
    (ha : |a|≤B) (hb : |b|≤B) (hc : |c|≤B) {z : Vec} (hz : Small X z) :
    SmallMat ((B+1)^2*X) (mult a b c z) := by
  let shift := fun v : Vec => ![a*v 2,v 0+b*v 2,v 1+c*v 2]
  have hs {Y : ℤ} (hY : 0≤Y) (v : Vec) (h : Small Y v) : Small ((B+1)*Y) (shift v) := by
    have prod (t : ℤ) (ht : |t|≤B) : |t*v 2|≤B*Y := by
      rw [abs_mul]; exact mul_le_mul ht (h 2) (abs_nonneg _) (by omega)
    intro i; fin_cases i
    · change |a*v 2|≤_; nlinarith only [prod a ha,hY]
    · change |v 0+b*v 2|≤_; linarith [abs_add_le (v 0) (b*v 2),h 0,prod b hb]
    · change |v 1+c*v 2|≤_; linarith [abs_add_le (v 1) (c*v 2),h 1,prod c hc]
  have one := hs hX z hz
  have two := hs (mul_nonneg (by omega) hX) (shift z) one
  have hl : X≤(B+1)*X := by nlinarith only [mul_nonneg (show 0≤B by omega) hX]
  have ht : (B+1)*X≤(B+1)^2*X := by
    have h := mul_le_mul_of_nonneg_left hl (by omega : 0≤B+1)
    nlinarith only [h]
  intro i j; fin_cases j
  · exact (hz _).trans (hl.trans ht)
  · exact (one _).trans ht
  · simpa only [pow_two,mul_assoc] using two i

theorem uses_small_solution {B P : ℤ} (hB : 0≤B) (hP : 0≤P) {M : Mat}
    (hM : SmallMat B M) (hn : M.det≠0) (z : Vec) (hz : Small P (M.mulVec z)) :
    Small (6*(max B P)^3) z := by
  let T := max B P
  have hT : 0≤T := hB.trans (le_max_left ..)
  have hc : M.cramer (M.mulVec z)=M.det • z := by
    rw [Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  intro i
  have bound : |M.cramer (M.mulVec z) i|≤6*T^3 := by
    rw [Matrix.cramer_apply]; apply CubicTranslationHeight.det_bound _ hT
    intro j k; rw [Matrix.updateCol_apply]; split
    · exact (hz _).trans (le_max_right ..)
    · exact (hM ..).trans (le_max_left ..)
  rw [hc] at bound; change |M.det*z i|≤_ at bound; rw [abs_mul] at bound
  have hdet : 1≤|M.det| := Int.one_le_abs hn
  exact (by simpa using mul_le_mul_of_nonneg_right hdet (abs_nonneg (z i)) : |z i|≤|M.det| * |z i|).trans bound

def prodBound (B X Y : ℤ) := 3*((B+1)^2*X)*Y
def stepBound (B : ℤ) := 6*(max B (prodBound B B (prodBound B (3*B) (3*B))))^3

theorem product_small {a b c B X Y : ℤ} (hB : 1≤B) (hX : 0≤X) (hY : 0≤Y)
    (ha : |a|≤B) (hb : |b|≤B) (hc : |c|≤B) {x y : Vec} (hx : Small X x) (hy : Small Y y) :
    Small (prodBound B X Y) ((mult a b c x).mulVec y) :=
  mulVec_small (mul_nonneg (sq_nonneg _) hX) hY (columns_small hB hX ha hb hc hx) hy

theorem step_values {a b c B d : ℤ} (hB : 1≤B) (hd : 1≤d)
    (ha : |a|≤B) (hb : |b|≤B) (hc : |c|≤B) (I J : Mat) (hI : SmallMat B I) (hJ : SmallMat B J)
    (det : J.det≠0) (num x q : Vec) (hr : Small B num) (hx : Small 1 x)
    (transport : d • J.mulVec q=(mult a b c num).mulVec ((mult a b c (I.mulVec x)).mulVec (I.mulVec x))) :
    Small (stepBound B) q := by
  have bb : 0≤B := by omega
  have hu : Small (3*B) (I.mulVec x) := by simpa using mulVec_small bb zero_le_one hI hx
  have hs := product_small hB (by positivity) (by positivity) ha hb hc hu hu
  have hp : 0≤prodBound B (3*B) (3*B) := by unfold prodBound; positivity
  have h := product_small hB bb hp ha hb hc hr hs
  rw [←transport] at h
  apply uses_small_solution bb (by unfold prodBound; positivity) hJ det
  intro i
  have hh := h i
  change |d*(J.mulVec q i)|≤_ at hh
  rw [abs_mul,abs_of_nonneg (by omega : 0≤d)] at hh
  exact (by simpa using mul_le_mul_of_nonneg_right hd (abs_nonneg (J.mulVec q i)) : |J.mulVec q i|≤d*|J.mulVec q i|).trans hh

theorem norm_values {a b c B ν : ℤ} (hB : 1≤B) (hν : 1≤ν)
    (ha : |a|≤B) (hb : |b|≤B) (hc : |c|≤B) (I : Mat) (hI : SmallMat B I)
    (x : Vec) (hx : Small 1 x) (g : ℤ) (eq : ν*g=(orderNorm a b c).val (I.mulVec x)) :
    |g|≤6*((B+1)^2*(3*B))^3 := by
  have hu : Small (3*B) (I.mulVec x) := by simpa using mulVec_small (by omega) zero_le_one hI hx
  have hm := columns_small hB (by omega) ha hb hc hu
  have hh := CubicTranslationHeight.det_bound _ (by positivity) hm
  rw [orderNorm_val] at eq
  change ν*g=(mult a b c (I.mulVec x)).det at eq
  rw [←eq,abs_mul,abs_of_nonneg (by omega : 0≤ν)] at hh
  exact (by simpa using mul_le_mul_of_nonneg_right hν (abs_nonneg g) : |g|≤ν*|g|).trans hh

theorem grid_cubic_small (i : Fin 10) : Small 1 (cubicGrid i) := by
  intro j; fin_cases i <;> fin_cases j <;> decide +kernel

theorem grid_quadratic_small (i : Fin 6) : Small 1 (quadraticGrid i) := by
  intro j; fin_cases i <;> fin_cases j <;> decide +kernel

/-- The two algebraic transport equations imply bounded coefficients of the
actual dense maps, uniformly in the magnitudes of the principal generators. -/
theorem transported_coefficients {a b c B ν d : ℤ} (hB : 1≤B) (hν : 1≤ν) (hd : 1≤d)
    (ha : |a|≤B) (hb : |b|≤B) (hc : |c|≤B) (I J : Mat) (hI : SmallMat B I) (hJ : SmallMat B J)
    (det : J.det≠0) (num : Vec) (hr : Small B num)
    (g : Fin 10 → ℤ) (q : Fin 3 → Fin 6 → ℤ)
    (normId : ∀ x,ν*(form cubics g).val x=(orderNorm a b c).val (I.mulVec x))
    (transport : ∀ x,d • J.mulVec (fun j => (form quadratics (q j)).val x)=
      (mult a b c num).mulVec ((mult a b c (I.mulVec x)).mulVec (I.mulVec x))) :
    (∀ i,|g i|≤14*(6*((B+1)^2*(3*B))^3)) ∧
      ∀ i j,|q i j|≤3*stepBound B := by
  constructor
  · apply cubic_coefficients _ _ (by positivity)
    intro j; exact norm_values hB hν ha hb hc I hI _ (grid_cubic_small j) _ (normId _)
  · intro i; apply quadratic_coefficients
    · unfold stepBound; have := le_max_left B (prodBound B B (prodBound B (3*B) (3*B))); positivity
    · intro j; exact step_values hB hd ha hb hc I J hI hJ det num _ _ hr (grid_quadratic_small j) (transport _) i

end CubicIdealHeights

/-! Fixed-width signed fields for the exact dense certificate read by the original checker. -/
namespace CubicDenseEncoding
open CubicDenseCertificates CubicNormCertificates CubicCertificateLattice
open CubicIdealHeights
def WInt (w : ℕ) := Fin (2^(w+2))
def decode (w : ℕ) (x : WInt w) : ℤ := (x.val:ℤ)-2^w

def encode (w : ℕ) (z : ℤ) (hz : |z|≤(2:ℤ)^w) : WInt w :=
  ⟨(z+2^w).toNat,by
    have h := abs_le.mp hz
    have hp := Nat.one_le_two_pow (n:=w)
    have h' : (2:ℤ)^w=(2^w:ℕ) := by norm_cast
    rw [h'] at h ⊢
    rw [pow_add]; simp only [Nat.reducePow]
    omega⟩

theorem decode_encode (w : ℕ) (z : ℤ) (hz : |z|≤(2:ℤ)^w) : decode w (encode w z hz)=z := by
  unfold decode encode; dsimp only
  rw [Int.toNat_of_nonneg (by linarith [(abs_le.mp hz).1])]; ring

structure Packed (s w : ℕ) where
  cubics : Fin s → Fin 10 → WInt w
  quadratics : Fin s → Fin 3 → Fin 6 → WInt w
  output : Fin 3 → Fin 3 → WInt w
  value : WInt w
  lift : Fin 3 → WInt w

def read {s w : ℕ} (p : Packed s w) : Dense :=
  ⟨List.ofFn (fun j => ⟨fun k => decode w (p.cubics j k),fun k l => decode w (p.quadratics j k l)⟩),
    fun k l => decode w (p.output k l),decode w p.value,fun k => decode w (p.lift k)⟩

def Fits (w : ℕ) (d : Dense) :=
  (∀ j : Fin d.steps.length,∀ k,|(d.steps.get j).cubic k|≤(2:ℤ)^w) ∧
  (∀ j : Fin d.steps.length,∀ k l,|(d.steps.get j).quadratic k l|≤(2:ℤ)^w) ∧
  (∀ k l,|d.output k l|≤(2:ℤ)^w) ∧ |d.value|≤(2:ℤ)^w ∧ ∀ k,|d.residueLift k|≤(2:ℤ)^w

def write (w : ℕ) (d : Dense) (h : Fits w d) : Packed d.steps.length w :=
  ⟨fun j k => encode w _ (h.1 j k),fun j k l => encode w _ (h.2.1 j k l),
    fun k l => encode w _ (h.2.2.1 k l),encode w _ h.2.2.2.1,fun k => encode w _ (h.2.2.2.2 k)⟩

theorem roundtrip (w : ℕ) (d : Dense) (h : Fits w d) : read (write w d h)=d := by
  cases d with | mk steps M val lift =>
    simp only [read,write,decode_encode]
    congr 1
    exact (List.ofFn_get steps)

def bitCount (s w : ℕ) := (s*(10+3*6)+3*3+1+3)*(w+2)

theorem quadratic_budget (S w s : ℕ) (hw : w≤S) (hs : s≤S) :
    bitCount s w≤41*(S+2)^2 := by
  unfold bitCount; simp only [Nat.reduceMul,Nat.reduceAdd]
  nlinarith only [Nat.mul_le_mul hs hw,Nat.mul_le_mul hs (show 2≤2 by decide),hw,
    Nat.zero_le (S*S),Nat.zero_le S]

theorem packed_acceptance (a b c : ℤ) (A : Mat) (off : Vec) (t : ℤ) (d : Dense)
    (w : ℕ) (h : Fits w d) :
    test a b c A off t (read (write w d h))=test a b c A off t d := by rw [roundtrip]
end CubicDenseEncoding

namespace CubicTransportBits
open CubicIdealHeights CubicDenseCertificates CubicNormCertificates CubicCertificateLattice
open CubicNormCompleteness

theorem polynomial_caps (B : ℤ) (hB : 1 ≤ B) :
    14*(6*((B+1)^2*(3*B))^3) ≤ 2^24*(B+1)^21 ∧ 3*stepBound B ≤ 2^24*(B+1)^21 := by
  let t := B-1
  have ht : 0 ≤ t := sub_nonneg.mpr hB
  have eq : B=t+1 := by dsimp [t]; ring
  have mx : B ≤ prodBound B B (prodBound B (3*B) (3*B)) := by
    rw [eq]; apply sub_nonneg.mp; unfold prodBound; ring_nf; positivity
  rw [stepBound,max_eq_right mx,eq]
  constructor
  · apply sub_nonneg.mp; ring_nf; positivity
  · apply sub_nonneg.mp; unfold prodBound; ring_nf; positivity

theorem encoded_transport {a b c B ν d : ℤ} (S : ℕ) (hB : 1 ≤ B) (bits : B ≤ 2^S)
    (hν : 1 ≤ ν) (hd : 1 ≤ d) (ha : |a|≤B) (hb : |b|≤B) (hc : |c|≤B)
    (I J : Mat) (hI : SmallMat B I) (hJ : SmallMat B J) (det : J.det≠0) (num : Vec) (hr : Small B num)
    (g : Fin 10 → ℤ) (q : Fin 3 → Fin 6 → ℤ)
    (normId : ∀ x,ν*(form cubics g).val x=(orderNorm a b c).val (I.mulVec x))
    (transport : ∀ x,d • J.mulVec (fun j => (form quadratics (q j)).val x)=
      (mult a b c num).mulVec ((mult a b c (I.mulVec x)).mulVec (I.mulVec x))) :
    (∀ i,|g i|≤(2:ℤ)^(24+21*(S+1))) ∧ ∀ i j,|q i j|≤(2:ℤ)^(24+21*(S+1)) := by
  have eq : (2:ℤ)^(24+21*(S+1))=2^24*((2:ℤ)^(S+1))^21 := by rw [Nat.mul_comm 21,pow_add,pow_mul]
  have h : B+1 ≤ (2:ℤ)^(S+1) := by rw [pow_succ]; omega
  have main := transported_coefficients hB hν hd ha hb hc I J hI hJ det num hr g q normId transport
  obtain ⟨h1,h2⟩ := polynomial_caps B hB
  have endBound : (2:ℤ)^24*(B+1)^21 ≤ (2:ℤ)^(24+21*(S+1)) := by
    rw [eq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) h _) (by positivity)
  exact ⟨fun i => (main.1 i).trans (h1.trans endBound),fun i j => (main.2 i j).trans (h2.trans endBound)⟩

theorem lift_bound (A H : Mat) (off r lift : Vec) (B m : ℤ) (bb : 0 ≤ B) (bm : 0 ≤ m)
    (hA : SmallMat B A) (hH : SmallMat B H) (ho : Small B off) (hr : Small m r) (det : A.det≠0)
    (eq : H.mulVec r=off+A.mulVec lift) :
    Small (6*(max B (3*B*m+B))^3) lift := by
  apply uses_small_solution bb (by positivity) hA det
  intro i
  have he := congrFun eq i
  change H.mulVec r i=off i+A.mulVec lift i at he
  have h := mulVec_small bb bm hH hr i
  rw [show A.mulVec lift i=H.mulVec r i-off i by linarith only [he]]
  exact (abs_sub _ _).trans (add_le_add h (ho i))
end CubicTransportBits

/-! Apply the geometry-of-numbers construction to the actual power coordinates
of a monic cubic with one real root and a nonreal conjugate pair. -/
namespace CubicOrderBalance
open CubicNormCertificates CubicDenseCertificates CubicNormCompleteness CubicPrincipalStates
open CubicMinkowskiBalance CubicBalancedHeights CubicCertificateBounds

def rows (θ u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,1,0; θ,u,v; θ^2,u^2-v^2,2*u*v]

theorem determinant (θ u v : ℝ) : (rows θ u v).det=v*((θ-u)^2+v^2) := by
  simp [rows,Matrix.det_fin_three]; ring

noncomputable def powerBasis (θ u v : ℝ) (hv : 0 < v) : Basis (Fin 3) ℝ Triple :=
  basisOfLinearIndependentOfCardEqFinrank (Matrix.linearIndependent_rows_of_det_ne_zero
    (show (rows θ u v).det≠0 by rw [determinant]; positivity)) (by simp [Triple])

theorem basis_row (θ u v : ℝ) (hv : 0 < v) (i : Fin 3) : powerBasis θ u v hv i=rows θ u v i := by
  simp [powerBasis,Matrix.row]

theorem coordinate (θ u v : ℝ) (hv : 0 < v) (z : Vec) :
    coords (powerBasis θ u v hv) z =
    ![realValue θ z,(z 0:ℝ)+u*z 1+(u^2-v^2)*z 2,v*z 1+(2*u*v)*z 2] := by
  ext j; fin_cases j <;> simp [coords,Fin.sum_univ_three,basis_row,rows,realValue] <;> ring

theorem volume_parameter (θ u v : ℝ) (hv : 0 < v) :
    (Matrix.of (powerBasis θ u v hv)).det=v*((θ-u)^2+v^2) := by
  have h : Matrix.of (powerBasis θ u v hv)=rows θ u v := by ext i j; exact congrFun (basis_row θ u v hv i) j
  rw [h,determinant]

structure Signature (a b c : ℤ) (θ u v : ℝ) : Prop where
  pos : 0 < v
  constant : (a:ℝ)=θ*(u^2+v^2)
  linear : (b:ℝ)= -(2*θ*u+u^2+v^2)
  quadratic : (c:ℝ)=θ+2*u
  independent : ∀ z : Vec,realValue θ z=0 → z=0

theorem norm_formula {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (z : Vec) :
    ((orderNorm a b c).val z:ℝ)=
      realValue θ z*imagSq (coords (powerBasis θ u v σ.pos) z) := by
  rw [orderNorm_val,Matrix.det_fin_three,coordinate]
  simp [columns,realValue,imagSq,σ.constant,σ.linear,σ.quadratic]
  ring

theorem norm_lower {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (z : Vec) (hz : z≠0) :
    1≤|coords (powerBasis θ u v σ.pos) z 0| * imagSq (coords (powerBasis θ u v σ.pos) z) := by
  let w := coords (powerBasis θ u v σ.pos) z
  have hpos : 0 < v := σ.pos
  have hp : 0 < imagSq w := by
    by_contra! h
    have zw : w 1=0 ∧ w 2=0 := by
      change w 1^2+w 2^2 ≤ 0 at h
      constructor <;> nlinarith [sq_nonneg (w 1),sq_nonneg (w 2)]
    have h₂ := zw.2
    dsimp [w] at h₂
    rw [coordinate] at h₂
    change v*z 1+2*u*v*z 2=0 at h₂
    let y : Vec := ![z 1+c*z 2,-z 2,0]
    have hy : realValue θ y=0 := by
      apply mul_left_cancel₀ (ne_of_gt hpos)
      have y0 : y 0=z 1+c*z 2 := rfl
      have y1 : y 1= -z 2 := rfl
      have y2 : y 2=0 := rfl
      simp only [realValue,y0,y1,y2,Int.cast_zero,Int.cast_add,Int.cast_mul,Int.cast_neg,σ.quadratic,
        mul_zero,add_zero]
      linear_combination h₂
    have eq := σ.independent y hy
    have e₁ := congrFun eq 1
    have e₀ := congrFun eq 0
    change -z 2=0 at e₁
    change z 1+c*z 2=0 at e₀
    have zz : z 2=0 := by omega
    rw [zz,mul_zero,add_zero] at e₀
    have r := zw.1
    dsimp [w] at r
    rw [coordinate] at r
    change (z 0:ℝ)+u*z 1+(u^2-v^2)*z 2=0 at r
    simp [zz,e₀] at r
    exact hz (by ext i; fin_cases i <;> assumption)
  have hr : realValue θ z ≠ 0 := fun h => hz (σ.independent z h)
  have N := norm_formula σ z
  have nz : (orderNorm a b c).val z≠0 := by
    intro h; rw [h,Int.cast_zero] at N; exact (mul_ne_zero hr hp.ne') N.symm
  have h : (1:ℝ)≤|(((orderNorm a b c).val z:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs nz
  rw [N,abs_mul,abs_of_pos hp] at h
  have hw : w 0=realValue θ z := by simp [w,coordinate]
  change 1≤|w 0| * imagSq w; rw [hw]; exact h

theorem scale_element {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (B t : ℝ) (hB : 1 ≤ B) (ht : 0 < t) (large : |v*((θ-u)^2+v^2)| < B^3) :
    ∃ z : Vec, 0 < realValue θ z ∧ Balanced (2*B) t (realValue θ z)
      (imagSq (coords (powerBasis θ u v σ.pos) z)) ∧
      1 ≤ (orderNorm a b c).val z ∧ ((orderNorm a b c).val z:ℝ) ≤ (2*B)^3 := by
  have cov : |(Matrix.of (powerBasis θ u v σ.pos)).det| < B^3 := by rw [volume_parameter]; exact large
  obtain ⟨z,_,pos,bal,lo,hi⟩ := balanced_point _ B t hB ht cov (norm_lower σ)
  have h0 : coords (powerBasis θ u v σ.pos) z 0=realValue θ z := by simp [coordinate]
  rw [h0] at pos bal lo hi
  rw [← norm_formula σ] at lo hi
  exact ⟨z,pos,bal,by exact_mod_cast lo,hi⟩

end CubicOrderBalance

namespace CubicOrderUnitBound
open CubicNormCertificates CubicDenseCertificates CubicNormCompleteness CubicPrincipalStates
open CubicOrderBalance CubicBalancedHeights CubicCertificateLattice

theorem discriminant {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) :
    4*(v*((θ-u)^2+v^2))^2=
      -((c:ℝ)^2*b^2+4*b^3-4*a*c^3-27*a^2-18*a*b*c) := by
  push_cast; rw [σ.constant,σ.linear,σ.quadratic]; ring

theorem covolume_bound {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (H : ℕ)
    (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) :
    |v*((θ-u)^2+v^2)| < ((4*(H+1):ℕ):ℝ)^3 := by
  let X := (H:ℝ)+1
  have hX : 1 ≤ X := by dsimp [X]; linarith [Nat.cast_nonneg (α:=ℝ) H]
  have aa : |(a:ℝ)|≤X := (show |(a:ℝ)|≤(H:ℝ) by exact_mod_cast ha).trans (by dsimp [X]; linarith)
  have bb : |(b:ℝ)|≤X := (show |(b:ℝ)|≤(H:ℝ) by exact_mod_cast hb).trans (by dsimp [X]; linarith)
  have cc : |(c:ℝ)|≤X := (show |(c:ℝ)|≤(H:ℝ) by exact_mod_cast hc).trans (by dsimp [X]; linarith)
  have hs (j k : ℕ) (h : j ≤ k) : X^j ≤ X^k := pow_le_pow_right₀ hX h
  have h1 : |(b:ℝ)^3|≤X^4 := (by simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg (b:ℝ)) bb 3 : _ ≤ X^3).trans (hs 3 4 (by decide))
  have h2 : |(a:ℝ)*c^3|≤X^4 := by
    rw [abs_mul,abs_pow]; calc _ ≤ X*X^3 := mul_le_mul aa (pow_le_pow_left₀ (abs_nonneg _) cc _) (by positivity) (by linarith)
                              _ = _ := by ring
  have h3 : (a:ℝ)^2 ≤ X^4 := (by simpa using pow_le_pow_left₀ (abs_nonneg _) aa 2 : _ ≤ X^2).trans (hs 2 4 (by decide))
  have h4 : |(a:ℝ)*b*c|≤X^4 := by
    rw [abs_mul,abs_mul]
    have h := mul_le_mul (mul_le_mul aa bb (abs_nonneg _) (by linarith)) cc (abs_nonneg _) (by positivity)
    calc _ ≤ X*X*X := h
         _ = X^3 := by ring
         _ ≤ _ := hs 3 4 (by decide)
  let d := v*((θ-u)^2+v^2)
  have disc := discriminant σ
  have bound : 4*d^2 ≤ 53*X^4 := by
    dsimp [d]
    nlinarith only [disc,(abs_le.mp h1).1,(abs_le.mp h2).2,h3,(abs_le.mp h4).2,
      mul_nonneg (sq_nonneg (c:ℝ)) (sq_nonneg (b:ℝ))]
  have dd : |d| < 4*X^2 := by
    apply lt_of_not_ge
    intro bad
    have hh := pow_le_pow_left₀ (show 0 ≤ 4*X^2 by positivity) bad 2
    rw [sq_abs] at hh
    nlinarith only [hh,bound,pow_pos (show 0 < X by linarith) 4]
  push_cast
  apply dd.trans_le
  change 4*X^2 ≤ (4*X)^3
  nlinarith only [hs 2 3 (by decide),pow_nonneg (show 0 ≤ X by linarith) 3]

def factor (B : ℕ) := 4*(2*B)^3
def stateCap (B : ℕ) := ((2*B)^3+1)^9
def unitCap (B : ℕ) : ℝ := ((2*B:ℕ):ℝ)^3*(factor B:ℝ)^(stateCap B)

set_option maxHeartbeats 2000000 in
theorem from_coefficients {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (H : ℕ) (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) :
    ∃ z : Vec,(orderNorm a b c).val z=1 ∧ 2 ≤ realValue θ z ∧ realValue θ z ≤ unitCap (4*(H+1)) := by
  let B := 4*(H+1)
  let W : ℝ := 2*(B:ℝ)
  let K : ℝ := factor B
  have hB : (1:ℝ) ≤ B := by dsimp [B]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) H]
  have hW : 1 ≤ W := by dsimp [W]; linarith
  have hk : K=4*W^3 := by simp [K,factor,W]
  have hK : 1 ≤ K := by rw [hk]; nlinarith only [one_le_pow₀ hW (n:=3)]
  have hroot : θ^3=(a:ℝ)+b*θ+c*θ^2 := by rw [σ.constant,σ.linear,σ.quadratic]; ring
  choose η hp bal nlo nhi using fun j : ℕ => scale_element σ B (K^j) hB (pow_pos (by linarith) _) (covolume_bound σ H ha hb hc)
  have hbnd (j) : (orderNorm a b c).val (η j) ≤ ((2*B)^3:ℕ) := by exact_mod_cast nhi j
  apply expanding_unit a b c θ hroot ((2*B)^3) η (fun j => nlo j) hbnd hp
  · intro i j hij
    have s1 := (bal i).2.1
    have s2 := (bal j).1
    change realValue θ (η i) ≤ W*K^i at s1
    change K^j/W^2 ≤ realValue θ (η j) at s2
    have ub := (div_le_iff₀ (by positivity : 0 < W^2)).mp s2
    have ord := pow_le_pow_right₀ hK (Nat.succ_le_of_lt hij)
    rw [pow_succ] at ord
    apply le_of_mul_le_mul_right (a:=W^2) _ (by positivity)
    have eq : K^i*K=4*W^3*K^i := by rw [hk]; ring
    nlinarith only [ub,ord,eq,mul_le_mul_of_nonneg_right s1 (sq_nonneg W),mul_nonneg (pow_nonneg (by linarith : 0 ≤ W) 3) (pow_nonneg (by linarith : 0 ≤ K) i)]
  · intro i j _ hj
    have s1 := (bal i).1
    have s2 := (bal j).2.1
    change K^i/W^2 ≤ realValue θ (η i) at s1
    change realValue θ (η j) ≤ W*K^j at s2
    have lo : 1 ≤ realValue θ (η i)*W^2 := (one_le_pow₀ hK).trans ((div_le_iff₀ (by positivity : 0 < W^2)).mp s1)
    have hi := pow_le_pow_right₀ hK hj
    change realValue θ (η j) ≤ unitCap B*realValue θ (η i)
    have eu : unitCap B=W^3*K^(stateCap B) := by simp [unitCap,W,K]
    rw [eu]
    change K^j ≤ K^(stateCap B) at hi
    have lhs := mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ W)
    have rhs := mul_le_mul_of_nonneg_right lo (mul_nonneg (zero_le_one.trans hW) (pow_nonneg (zero_le_one.trans hK) (stateCap B)))
    nlinarith only [s2,lhs,rhs]

end CubicOrderUnitBound

namespace CubicCongruentUnit
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicNormCompleteness
open CubicPrincipalStates CubicOrderBalance CubicOrderUnitBound CubicResiduePeriod

theorem powers (a b c : ℤ) (θ : ℝ) (hθ : θ^3=a+b*θ+c*θ^2) (u : Vec) (j : ℕ) :
    (orderNorm a b c).val (((mult a b c u)^j).mulVec seed)=((orderNorm a b c).val u)^j ∧
    realValue θ (((mult a b c u)^j).mulVec seed)=(realValue θ u)^j := by
  induction j with
  | zero => simp only [pow_zero,Matrix.one_mulVec]; exact ⟨norm_seed ..,by simp [realValue,seed]⟩
  | succ j ih =>
    rw [pow_succ',←Matrix.mulVec_mulVec,CubicNormCompleteness.norm_mul,real_product a b c θ hθ,ih.1,ih.2,pow_succ',pow_succ']
    exact ⟨rfl,rfl⟩

theorem congruent_unit {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (H D : ℕ) (hD : 0<D) (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) :
    ∃ z : Vec,(orderNorm a b c).val z=1 ∧ (∀ i,(D:ℤ)∣z i-seed i) ∧
      2≤realValue θ z ∧ realValue θ z≤unitCap (4*(H+1))^(D^3) := by
  obtain ⟨w,hn,hlo,hhi⟩ := from_coefficients σ H ha hb hc
  let M := mult a b c w
  have det : M.det=1 := (orderNorm_val a b c w).symm.trans hn
  have isU : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (det ▸ isUnit_one)
  obtain ⟨U,hu⟩ := isU
  obtain ⟨j,hj,bj,fix⟩ := period_le U D hD seed
  rw [hu] at fix
  let z := (M^j).mulVec seed
  have root : θ^3=(a:ℝ)+b*θ+c*θ^2 := by rw [σ.constant,σ.linear,σ.quadratic]; ring
  obtain ⟨nval,rval⟩ := powers a b c θ root w j
  change (orderNorm a b c).val z=_ at nval
  change realValue θ z=_ at rval
  refine ⟨z,by simpa [hn] using nval,fix,?_,?_⟩
  · have h := pow_le_pow_right₀ (show 1≤realValue θ w by linarith) (show 1≤j from hj)
    rw [pow_one] at h
    exact rval ▸ hlo.trans h
  · rw [rval]
    exact (pow_le_pow_left₀ (by linarith) hhi j).trans (pow_le_pow_right₀ (by linarith) bj)
end CubicCongruentUnit

namespace CubicIrreducibleOrder
open Polynomial CubicNormCertificates CubicDenseCertificates CubicPrincipalStates CubicOrderBalance
open CubicCongruentUnit CubicOrderUnitBound CubicCertificateLattice

noncomputable def defining (a b c : ℤ) : ℚ[X] := X^3-(C (c:ℚ)*X^2+C (b:ℚ)*X+C (a:ℚ))

theorem independent (a b c : ℤ) (θ : ℝ) (irred : Irreducible (defining a b c))
    (root : θ^3=a+b*θ+c*θ^2) (z : Vec) (hz : realValue θ z=0) : z=0 := by
  let P := defining a b c
  have hp : P.Monic := by dsimp [P,defining]; monicity!
  have hd : P.natDegree=3 := by dsimp [P,defining]; compute_degree!
  have hpv : aeval θ P=0 := by simp [P,defining]; linarith
  have eq : P=minpoly ℚ θ := minpoly.eq_of_irreducible_of_monic irred hpv hp
  let g : ℚ[X] := C (z 0:ℚ)*X^0+C (z 1:ℚ)*X^1+C (z 2:ℚ)*X^2
  have hg : aeval θ g=0 := by simp [g,realValue] at hz ⊢; linarith
  have dvd : P∣g := eq ▸ minpoly.dvd ℚ θ hg
  have hzero : g=0 := by
    by_cases hn : g=0
    · exact hn
    exfalso
    have h := natDegree_le_of_dvd dvd hn
    have h' : g.natDegree≤2 := by dsimp [g]; compute_degree!
    omega
  have co (i : ℕ) := congrArg (fun p : ℚ[X] => p.coeff i) hzero
  have h0 := co 0
  have h1 := co 1
  have h2 := co 2
  simp only [g,coeff_add,coeff_C_mul_X_pow,coeff_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  ext i; fin_cases i
  · exact_mod_cast h0
  · exact_mod_cast h1
  · exact_mod_cast h2

/-- Raw irreducibility and the real factorization imply the exact order-unit bound. -/
theorem congruent_from_polynomial (a b c : ℤ) (θ u v : ℝ) (hv : 0<v)
    (irred : Irreducible (defining a b c)) (h₀ : (a:ℝ)=θ*(u^2+v^2))
    (h₁ : (b:ℝ)= -(2*θ*u+u^2+v^2)) (h₂ : (c:ℝ)=θ+2*u)
    (H D : ℕ) (hD : 0<D) (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) :
    ∃ z : Vec,(orderNorm a b c).val z=1 ∧ (∀ i,(D:ℤ)∣z i-seed i) ∧
      2≤realValue θ z ∧ realValue θ z≤unitCap (4*(H+1))^(D^3) := by
  have root : θ^3=(a:ℝ)+b*θ+c*θ^2 := by rw [h₀,h₁,h₂]; ring
  exact congruent_unit ⟨hv,h₀,h₁,h₂,independent a b c θ irred root⟩ H D hD ha hb hc

end CubicIrreducibleOrder

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let claims : List Name := [`CubicFiberReduction.slab_drop,
    `CubicFiberReduction.faces_drop,
    `CubicFiberReduction.onUnion_correct,
    `CubicFiberReduction.linearRay_correct,
    `CubicFiberReduction.quadraticRay_correct,
    `CubicFiberReduction.fiber_bound,
    `CubicFiberReduction.fiber_min,
    `CubicFiberReduction.neighbors,
    `CubicFiberReduction.inner_or_face,
    `CubicFiberReduction.concaveChord_correct,
    `CubicFiberReduction.quadraticChord_correct,
    `CubicRadicalKernel.cone_spec,
    `CubicRadicalKernel.dot_add_vec,
    `CubicRadicalKernel.dot_axis,
    `CubicRadicalKernel.triple,
    `CubicRadicalKernel.kernel_of_affine,
    `CubicRadicalKernel.constant_of_steps,
    `CubicRadicalKernel.affine_of_kernel,
    `CubicRadicalKernel.select_spec,
    `CubicEssentialForms.quadratic_factors,
    `CubicEssentialForms.image_rat,
    `CubicEssentialForms.factor_sum_int,
    `CubicEssentialForms.pullback_int,
    `CubicEssentialForms.factors_pullback,
    `CubicEssentialForms.select_exists,
    `CubicAffineAxes.axes_sound,
    `CubicAffineAxes.axes_complete,
    `CubicAffineAxes.axis_correct,
    `CubicEssentialMinimum.direction_correct,
    `CubicEssentialMinimum.onCells_of_local,
    `CubicEssentialMinimum.solve_correct,
    `CubicEssentialMinimum.charts_of_factors,
    `CubicEssentialMinimum.quadratic_charts,
    `CubicEssentialMinimum.threshold_correct,
    `CubicFourDirections.local_sound,
    `CubicFourDirections.checked_sound,
    `CubicFourDirections.onList_complete,
    `CubicFourDirections.checked_complete,
    `CubicNormalSlice.square_loss,
    `CubicNormalSlice.oriented_cap,
    `CubicNormalSlice.minimumOnSlab_correct,
    `CubicRegularEnds.rescale_face,
    `CubicRegularEnds.grid_value,
    `CubicRegularEnds.grid_round,
    `CubicRegularEnds.grid_margin,
    `CubicRegularEnds.compact_face,
    `CubicRegularEnds.grid_exists,
    `CubicRegularEnds.max_spec,
    `CubicRegularEnds.lead_margin,
    `CubicRegularEnds.outside,
    `CubicRegularEnds.points_spec,
    `CubicRegularEnds.box_spec,
    `CubicRegularEnds.positive_correct,
    `CubicRegularEnds.negative_correct,
    `CubicRegularEnds.negative_exists,
    `CubicRegularEnds.terminates,
    `CubicRegularEnds.run_sound,
    `CubicRegularEnds.solve_correct,
    `CubicRegularEnds.grid_of_margin,
    `CubicRegularEnds.grid_card,
    `CubicRegularPolyhedra.local_correct,
    `CubicRegularPolyhedra.onCone_ready,
    `CubicRegularPolyhedra.collection_correct,
    `CubicRegularPolyhedra.solve_correct,
    `CubicSecondOrder.quad_cont,
    `CubicSecondOrder.leading_scale,
    `CubicSecondOrder.leading_lift,
    `CubicSecondOrder.aux_formula,
    `CubicSecondOrder.face_sum_pos,
    `CubicSecondOrder.regularizer,
    `CubicSecondOrder.terminates,
    `CubicSecondOrder.lowQ_eq,
    `CubicSecondOrder.linear_bound,
    `CubicSecondOrder.outside,
    `CubicSecondOrder.solve_correct,
    `CubicNegativeSecondOrder.degree,
    `CubicNegativeSecondOrder.poly_cons,
    `CubicNegativeSecondOrder.samples,
    `CubicNegativeSecondOrder.parts,
    `CubicNegativeSecondOrder.lattice,
    `CubicNegativeSecondOrder.unbounded,
    `CubicNegativeSecondOrder.flip_parts,
    `CubicNegativeSecondOrder.grid_sign,
    `CubicCriticalTail.derivative,
    `CubicCriticalTail.gradient_zero,
    `CubicCriticalTail.second_identity,
    `CubicCriticalTail.singular_second,
    `CubicCriticalTail.quad_scale,
    `CubicCriticalTail.shift_eval,
    `CubicCriticalTail.shift_lead,
    `CubicCriticalTail.quad_append,
    `CubicCriticalTail.quad_scaled,
    `CubicCriticalTail.shift_quad,
    `CubicCriticalTail.inward_nonneg,
    `CubicCriticalTail.deriv_mix,
    `CubicCriticalTail.inward_zero,
    `CubicCriticalTail.regular_tail,
    `CubicCriticalTail.delta_quad,
    `CubicCriticalTail.fiber_correct,
    `CubicCriticalTail.deep_correct,
    `CubicCriticalTail.tail_correct,
    `CubicCriticalTail.exists_certificate,
    `CubicCriticalTail.solve_correct,
    `CubicCriticalTail.rational_witness_of_ray,
    `CubicCriticalTail.rational_witness,
    `CubicSingularCones.quadratic_on_cone,
    `CubicSingularCones.from_parts,
    `CubicSingularCones.cone_witness,
    `CubicSingularCones.rational_witness_of_cones,
    `CubicFourCritical.local_correct,
    `CubicFourCritical.collection_correct,
    `CubicFourCritical.solve_correct,
    `CubicFourCritical.cones_ready,
    `CubicDominantMinima.diagonal_value,
    `CubicDominantMinima.residual_bound,
    `CubicDominantMinima.quadratic_lead_zero,
    `CubicDominantMinima.dominant_margin,
    `CubicDominantMinima.direct_outside,
    `CubicDominantMinima.direct_correct,
    `CubicDominantMinima.binary_box,
    `CubicBinaryWitness.total_lt,
    `CubicBinaryWitness.abs_le_num,
    `CubicBinaryWitness.cost_le,
    `CubicBinaryWitness.encoded_box,
    `CubicBinaryWitness.verifier_complete,
    `CubicBinaryWitness.candidate_count,
    `CubicThresholdReduction.domain_spec,
    `CubicThresholdReduction.domain_rows,
    `CubicThresholdReduction.rec_spec,
    `CubicThresholdReduction.rank_exact,
    `CubicThresholdReduction.feasible_point,
    `CubicThresholdReduction.decode,
    `CubicThresholdReduction.literal_value,
    `CubicThresholdReduction.penalty_value,
    `CubicThresholdReduction.score,
    `CubicThresholdReduction.threshold_zero,
    `CubicThresholdReduction.penalty_length,
    `CubicThresholdReduction.sparse_size,
    `CubicRankPadding.padded_value,
    `CubicRankPadding.padded_size,
    `CubicRankPadding.embed_nonneg,
    `CubicRankPadding.embed_value,
    `CubicRankPadding.projection_le,
    `CubicRankPadding.threshold_iff,
    `CubicRankPadding.orthant_rank,
    `CubicStationaryBounds.axial_difference,
    `CubicStationaryBounds.rational_gap,
    `CubicStationaryBounds.subcritical_height,
    `CubicStationaryBounds.finite_margin,
    `CubicStationaryBounds.margin_spec,
    `CubicStationaryBounds.contact_alternative,
    `CubicRankFiveExample.factorization,
    `CubicRankFiveExample.value,
    `CubicRankFiveExample.attained,
    `CubicBalancedHeights.ratio,
    `CubicBalancedHeights.schedule,
    `CubicNormCompleteness.mult_mul,
    `CubicNormCompleteness.norm_mul,
    `CubicNormCompleteness.linear_val,
    `CubicNormCompleteness.read_matrix,
    `CubicNormCompleteness.norm_seed,
    `CubicNormCompleteness.at_seed,
    `CubicNormCompleteness.dense_complete,
    `CubicNormCompleteness.test_iff,
    `CubicSmallLatticeBases.pivot,
    `CubicSmallLatticeBases.small_basis,
    `CubicSmallLatticeBases.finite_states,
    `CubicPrincipalStates.det_multiples,
    `CubicPrincipalStates.repeated_ideal,
    `CubicPrincipalStates.real_product,
    `CubicPrincipalStates.unit_from_collision,
    `CubicPrincipalStates.expanding_unit,
    `CubicResiduePeriod.period_le,
    `CubicMinkowskiBalance.box_point,
    `CubicMinkowskiBalance.balanced_point,
    `CubicDenseHeights.cubic_eval,
    `CubicDenseHeights.cubic_coefficients,
    `CubicDenseHeights.quadratic_eval,
    `CubicDenseHeights.quadratic_coefficients,
    `CubicIdealHeights.mulVec_small,
    `CubicIdealHeights.columns_small,
    `CubicIdealHeights.uses_small_solution,
    `CubicIdealHeights.product_small,
    `CubicIdealHeights.step_values,
    `CubicIdealHeights.norm_values,
    `CubicIdealHeights.grid_cubic_small,
    `CubicIdealHeights.grid_quadratic_small,
    `CubicIdealHeights.transported_coefficients,
    `CubicDenseEncoding.decode_encode,
    `CubicDenseEncoding.roundtrip,
    `CubicDenseEncoding.quadratic_budget,
    `CubicDenseEncoding.packed_acceptance,
    `CubicTransportBits.polynomial_caps,
    `CubicTransportBits.encoded_transport,
    `CubicTransportBits.lift_bound,
    `CubicOrderBalance.determinant,
    `CubicOrderBalance.basis_row,
    `CubicOrderBalance.coordinate,
    `CubicOrderBalance.volume_parameter,
    `CubicOrderBalance.norm_formula,
    `CubicOrderBalance.norm_lower,
    `CubicOrderBalance.scale_element,
    `CubicOrderUnitBound.discriminant,
    `CubicOrderUnitBound.covolume_bound,
    `CubicOrderUnitBound.from_coefficients,
    `CubicCongruentUnit.powers,
    `CubicCongruentUnit.congruent_unit,
    `CubicIrreducibleOrder.independent,
    `CubicIrreducibleOrder.congruent_from_polynomial]
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  for decl in claims do
    unless env.contains decl do
      throwError "missing declaration {decl}"
  let (_, result) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in result.axioms do
    unless permitted.contains ax do
      throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} public theorems and their transitive axiom dependencies."
