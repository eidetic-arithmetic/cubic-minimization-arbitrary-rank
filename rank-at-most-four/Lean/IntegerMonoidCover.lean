import IntegerPolyhedronFeasibility
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Lemma 2.1. Finite free-monoid cover of the lattice in a rational
H-polyhedron. The algorithm only uses the input rows. A point is translated
backwards to a bounded list of integer hyperplane slices. Every recursive
slice removes an independent real recession direction. -/
namespace IntegerMonoidCover
open CubicPolyhedra RationalProjection IntegerPolyhedronFeasibility
open OneRecessionDirection

def asQ {n : ℕ} (r : ZRow n) : Inequality n := ⟨rational r.coeff,r.rhs⟩
def recZ {n : ℕ} (rs : List (ZRow n)) (v : Point n) := ∀ r∈rs, sumZ r.coeff v≤0
def realVec {n : ℕ} (v : Point n) : Fin n → ℝ := fun i => v i
def realDot {n : ℕ} (a : Point n) (v : Fin n → ℝ) : ℝ := ∑ i,(a i:ℝ)*v i
def recR {n : ℕ} (rs : List (ZRow n)) := realRecession (rs.map asQ)
noncomputable def dim {n : ℕ} (rs : List (ZRow n)) := rank (rs.map asQ)

theorem rat_dot {n : ℕ} (a v : Point n) : dot (rational a) (rational v)=(sumZ a v:ℚ) := by
  simp [dot,sumZ,rational]
theorem real_dot {n : ℕ} (a v : Point n) : realDot a (realVec v)=(sumZ a v:ℝ) := by
  simp [realDot,realVec,sumZ]
theorem asQ_spec {n : ℕ} (rs : List (ZRow n)) (x : Point n) :
    inPoly (rs.map asQ) (rational x) ↔ feasibleZ rs x := by
  simp only [inPoly,List.forall_mem_map,asQ,rat_dot,feasibleZ,ZRow.holds,Int.cast_le]
theorem recR_spec {n : ℕ} (rs : List (ZRow n)) (x : Fin n → ℝ) :
    x∈recR rs ↔ ∀ r∈rs, realDot r.coeff x≤0 := by
  simp [recR,realRecession,asQ,realDot,rational]
theorem rec_real {n : ℕ} {rs : List (ZRow n)} {v : Point n} (h : recZ rs v) :
    realVec v∈recR rs := (recR_spec ..).2 (fun r hr => by rw [real_dot]; exact_mod_cast h r hr)

theorem integral_rec {n : ℕ} (rs : List (ZRow n)) {d : Fin n → ℚ}
    (hd : inRec (rs.map asQ) d) : recZ rs (integral d) := by
  have hD : (0:ℚ)≤denominator d := by positivity
  intro r hr
  have hh := hd _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  change dot (rational r.coeff) d≤0 at hh
  have h : dot (rational r.coeff) (rational (integral d)) = dot (rational r.coeff) d*denominator d := by
    simp only [dot,rational,integral_eq,Finset.sum_mul,mul_assoc]
  rw [rat_dot] at h
  exact_mod_cast (h.le.trans (mul_nonpos_of_nonpos_of_nonneg hh hD))

def slice {n : ℕ} (rs : List (ZRow n)) (a : Point n) (b : ℤ) : List (ZRow n) :=
  ⟨a,b⟩ :: ⟨-a,-b⟩ :: rs

theorem slice_spec {n : ℕ} (rs : List (ZRow n)) (a x : Point n) (b : ℤ) :
    feasibleZ (slice rs a b) x ↔ feasibleZ rs x ∧ sumZ a x=b := by
  simp only [slice,feasibleZ,List.forall_mem_cons,ZRow.holds,sumZ,Pi.neg_apply,neg_mul,
    Finset.sum_neg_distrib,neg_le_neg_iff]
  constructor <;> intro h
  · exact ⟨h.2.2,le_antisymm h.1 h.2.1⟩
  · exact ⟨h.2.le,h.2.ge,h.1⟩

theorem slice_real {n : ℕ} (rs : List (ZRow n)) (a : Point n) (b : ℤ) (z : Fin n → ℝ) :
    z∈recR (slice rs a b) ↔ z∈recR rs ∧ realDot a z=0 := by
  simp only [recR_spec,slice,List.forall_mem_cons,realDot,Pi.neg_apply,Int.cast_neg,neg_mul,
    Finset.sum_neg_distrib,neg_nonpos]
  constructor <;> intro h
  · exact ⟨h.2.2,le_antisymm h.1 h.2.1⟩
  · exact ⟨h.2.le,h.2.ge,h.1⟩

def kernel {n : ℕ} (a : Point n) : Submodule ℝ (Fin n → ℝ) where
  carrier := {z | realDot a z=0}
  zero_mem' := by simp [realDot]
  add_mem' := by intro u v hu hv; change realDot a _=0; change realDot a u=0 at hu
                 change realDot a v=0 at hv
                 simp only [realDot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
                 change realDot a u+realDot a v=0; rw [hu,hv,add_zero]
  smul_mem' := by
    intro t z hz
    change realDot a z=0 at hz
    change realDot a (t • z)=0
    calc
      _ = t*realDot a z := by
        simp only [realDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl; intros; ring
      _ = 0 := by rw [hz,mul_zero]

theorem dim_drop {n : ℕ} (rs : List (ZRow n)) (a v : Point n) (b : ℤ)
    (hv : recZ rs v) (hne : sumZ a v≠0) : dim (slice rs a b)<dim rs := by
  apply Submodule.finrank_lt_finrank_of_lt
  have hsub : Submodule.span ℝ (recR (slice rs a b))≤Submodule.span ℝ (recR rs) :=
    Submodule.span_mono (fun z hz => ((slice_real ..).1 hz).1)
  apply lt_of_le_of_ne hsub
  intro he
  have hk : Submodule.span ℝ (recR (slice rs a b))≤kernel a :=
    Submodule.span_le.mpr (fun z hz => ((slice_real ..).1 hz).2)
  have hmem : realVec v∈Submodule.span ℝ (recR rs) := Submodule.subset_span (rec_real hv)
  rw [← he] at hmem
  have hz : realDot a (realVec v)=0 := hk hmem
  rw [real_dot] at hz
  exact hne (by exact_mod_cast hz)

def step {n : ℕ} (x v : Point n) (k : ℤ) : Point n := line x v k
theorem step_sum {n : ℕ} (a x v : Point n) (k : ℤ) :
    sumZ a (step x v k)=sumZ a x+k*sumZ a v := by
  simp only [sumZ,step,line,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intros; ring

theorem step_feasible {n : ℕ} {rs : List (ZRow n)} {x v : Point n}
    (hx : feasibleZ rs x) (hv : recZ rs v) (k : ℕ) : feasibleZ rs (step x v k) := by
  intro r hr
  change sumZ _ _ ≤ _
  rw [step_sum]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) (hv r hr))).trans (hx r hr)

def unitRow {n : ℕ} (k : Fin n) : Point n := fun i => if i=k then 1 else 0

theorem unit_sum {n : ℕ} (x : Point n) (k : Fin n) : sumZ (unitRow k) x=x k := by
  simp [sumZ,unitRow,ite_mul]
theorem sum_neg_vec {n : ℕ} (a v : Point n) : sumZ a (-v)= -sumZ a v := by
  simp [sumZ,Finset.sum_neg_distrib]

structure Piece (n : ℕ) where
  normal : Point n
  level : ℤ
  ray : Point n

def Piece.domain {n : ℕ} (p : Piece n) (rs : List (ZRow n)) := slice rs p.normal p.level
def Piece.valid {n : ℕ} (p : Piece n) (rs : List (ZRow n)) :=
  recZ rs p.ray ∧ sumZ p.normal p.ray≠0

def sides {n : ℕ} (rs : List (ZRow n)) (v : Point n) : List (Piece n) :=
  rs.flatMap fun r => (List.range (-(sumZ r.coeff v)).toNat).map fun (s : ℕ) => ⟨r.coeff,r.rhs-(s:ℤ),v⟩

def strips {n : ℕ} (k : Fin n) (v : Point n) : List (Piece n) :=
  (List.range (v k).natAbs).flatMap fun (s : ℕ) => [⟨unitRow k,(s:ℤ),v⟩,⟨unitRow k,s,-v⟩]

def descendingRow {n : ℕ} (rs : List (ZRow n)) (v : Point n) : Bool :=
  rs.any fun r => sumZ r.coeff v<0

def pieces {n : ℕ} (rs : List (ZRow n)) (k : Fin n) (v : Point n) :=
  if descendingRow rs v then sides rs v else strips k v

theorem pieces_valid {n : ℕ} {rs : List (ZRow n)} {k : Fin n} {v : Point n}
    (hv : recZ rs v) (hk : v k≠0) {p} (hp : p∈pieces rs k v) : p.valid rs := by
  unfold pieces at hp
  split at hp <;> rename_i h
  · obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    have hs' := List.mem_range.mp hs
    exact ⟨hv,by dsimp; omega⟩
  · have hzero (r) (hr : r∈rs) : sumZ r.coeff v=0 := by
      have hn : ¬sumZ r.coeff v<0 := fun hh => h (List.any_eq_true.mpr ⟨r,hr,decide_eq_true hh⟩)
      have := hv r hr; omega
    have hvneg : recZ rs (-v) := fun r hr => by rw [sum_neg_vec,hzero r hr,neg_zero]
    obtain ⟨s,_,hm⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact ⟨hv,by simpa only [unit_sum] using hk⟩
    · exact ⟨hvneg,by simp only [sum_neg_vec,unit_sum,neg_ne_zero]; exact hk⟩

theorem sides_cover {n : ℕ} {rs : List (ZRow n)} {x v : Point n}
    (hx : feasibleZ rs x) (hr : descendingRow rs v=true) :
    ∃ p∈sides rs v, ∃ y, feasibleZ (p.domain rs) y ∧ ∃ m : ℕ,x=step y p.ray m := by
  obtain ⟨r,hr',ht⟩ := List.any_eq_true.mp hr
  have hneg : sumZ r.coeff v<0 := of_decide_eq_true ht
  let back (k : ℕ) := step x v (-(k:ℤ))
  have hex : ∃ k : ℕ, ¬feasibleZ rs (back k) := by
    let s : ℕ := (r.rhs-sumZ r.coeff x).toNat
    have hf := hx r hr'
    change sumZ r.coeff x≤r.rhs at hf
    have hS : (s:ℤ)=r.rhs-sumZ r.coeff x := Int.toNat_of_nonneg (by omega)
    refine ⟨s+1,fun hh => ?_⟩
    have hbad := hh r hr'
    change sumZ r.coeff (step x v (-((s+1:ℕ):ℤ)))≤r.rhs at hbad
    rw [step_sum,Nat.cast_succ] at hbad
    have hmul := mul_le_mul_of_nonneg_left (show sumZ r.coeff v≤ -1 by omega)
        (show (0:ℤ)≤s+1 by omega)
    nlinarith
  classical
  let k := Nat.find hex
  have hbad : ¬feasibleZ rs (back k) := Nat.find_spec hex
  have h0 : back 0=x := by ext i; simp [back,step,line]
  have hk : 0<k := by by_contra! hn; have h := Nat.eq_zero_of_le_zero hn; rw [h,h0] at hbad; exact hbad hx
  let m := k-1
  have hm : m+1=k := by dsimp [m]; omega
  have hy : feasibleZ rs (back m) := by
    by_contra hh
    have hle := Nat.find_min' hex hh
    change k≤m at hle
    omega
  have he : x=step (back m) v m := by ext i; simp [back,step,line]
  have hmove : back k=step (back m) v (-1) := by
    rw [← hm]; ext i; simp [back,step,line]; ring
  unfold feasibleZ at hbad
  push_neg at hbad
  obtain ⟨row,hrow,hviol⟩ := hbad
  have ht' := hy row hrow
  change sumZ row.coeff (back m)≤row.rhs at ht'
  change ¬sumZ row.coeff (back k)≤row.rhs at hviol
  rw [hmove,step_sum] at hviol
  let s := (row.rhs-sumZ row.coeff (back m)).toNat
  have hs : (s:ℤ)=row.rhs-sumZ row.coeff (back m) := Int.toNat_of_nonneg (by omega)
  have hlt : s<(-(sumZ row.coeff v)).toNat := by omega
  exact ⟨⟨row.coeff,row.rhs-s,v⟩,List.mem_flatMap.mpr ⟨row,hrow,List.mem_map.mpr
    ⟨s,List.mem_range.mpr hlt,rfl⟩⟩,back m,(slice_spec ..).2 ⟨hy,by change sumZ row.coeff (back m)=row.rhs-(s:ℤ); omega⟩,m,he⟩

theorem strips_cover {n : ℕ} {rs : List (ZRow n)} {x v : Point n} {k : Fin n}
    (hx : feasibleZ rs x) (hv : recZ rs v) (hk : v k≠0) (hd : descendingRow rs v≠true) :
    ∃ p∈strips k v, ∃ y, feasibleZ (p.domain rs) y ∧ ∃ m : ℕ,x=step y p.ray m := by
  let q := x k/v k
  let e := x k%v k
  let y := step x v (-q)
  have he : 0≤e := Int.emod_nonneg _ hk
  have he' : e < |v k| := Int.emod_lt_abs _ hk
  have hcast : (e.toNat:ℤ)=e := Int.toNat_of_nonneg he
  have hr : e.toNat<(v k).natAbs := by
    have h := he'
    rw [← Int.natCast_natAbs,← hcast] at h
    exact_mod_cast h
  have hy : feasibleZ rs y := by
    intro r hm
    have hneg : ¬sumZ r.coeff v<0 := fun h => hd (List.any_eq_true.mpr ⟨r,hm,decide_eq_true h⟩)
    have h0 : sumZ r.coeff v=0 := le_antisymm (hv r hm) (le_of_not_gt hneg)
    change sumZ r.coeff (step x v (-q))≤r.rhs
    rw [step_sum,h0,mul_zero,add_zero]; exact hx r hm
  have hym : sumZ (unitRow k) y=e.toNat := by
    rw [unit_sum,hcast]
    have h := Int.emod_add_ediv (x k) (v k)
    change x k % v k+v k*q=x k at h
    change x k+(-q)*v k=e
    dsimp only [e]; nlinarith
  by_cases hq : 0≤q
  · refine ⟨⟨unitRow k,e.toNat,v⟩,List.mem_flatMap.mpr ⟨_,List.mem_range.mpr hr,List.mem_cons_self⟩,
      y,(slice_spec ..).2 ⟨hy,hym⟩,q.toNat,?_⟩
    rw [Int.toNat_of_nonneg hq]; ext i; simp [y,step,line]
  · refine ⟨⟨unitRow k,e.toNat,-v⟩,List.mem_flatMap.mpr ⟨_,List.mem_range.mpr hr,by simp⟩,
      y,(slice_spec ..).2 ⟨hy,hym⟩,(-q).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega : 0≤ -q)]; ext i; simp [y,step,line]


theorem branch_cover {n : ℕ} {rs : List (ZRow n)} {x v : Point n} {k : Fin n}
    (hx : feasibleZ rs x) (hv : recZ rs v) (hk : v k≠0) :
    ∃ p∈pieces rs k v, ∃ y, feasibleZ (p.domain rs) y ∧ ∃ m : ℕ, x=step y p.ray m := by
  unfold pieces
  split <;> rename_i hd
  · exact sides_cover hx hd
  · exact strips_cover hx hv hk hd

structure Cell (n : ℕ) where
  anchor : Point n
  rays : List (Point n)

def param {n : ℕ} (a : Point n) : (vs : List (Point n)) → (Fin vs.length → ℕ) → Point n
  | [],_ => a
  | v::vs,k => step (param a vs (Fin.tail k)) v (k ⟨0,by simp⟩)

def Cell.contains {n : ℕ} (c : Cell n) (x : Point n) := ∃ z, param c.anchor c.rays z=x

def vectors {n : ℕ} : (vs : List (Point n)) → Fin vs.length → (Fin n → ℝ)
  | [], i => i.elim0
  | v::vs,i => (Fin.cons (realVec v) (vectors vs) : Fin (vs.length+1) → Fin n → ℝ) i

theorem vectors_mem {n : ℕ} (vs : List (Point n)) (i : Fin vs.length) :
    ∃ v∈vs, vectors vs i=realVec v := by
  induction vs with
  | nil => exact i.elim0
  | cons v vs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨v,List.mem_cons_self,rfl⟩
    · obtain ⟨w,hm,hw⟩ := ih j
      exact ⟨w,List.mem_cons_of_mem _ hm,hw⟩

def Cell.good {n : ℕ} (c : Cell n) (rs : List (ZRow n)) :=
  feasibleZ rs c.anchor ∧ (∀ v∈c.rays, recZ rs v) ∧
  LinearIndependent ℝ (vectors c.rays) ∧ c.rays.length≤dim rs

def adjoin {n : ℕ} (v : Point n) (c : Cell n) : Cell n := ⟨c.anchor,v::c.rays⟩

theorem adjoin_contains {n : ℕ} (v : Point n) (c : Cell n) (x : Point n) :
    (adjoin v c).contains x ↔ ∃ y, c.contains y ∧ ∃ m : ℕ, x=step y v m := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_,⟨Fin.tail z,rfl⟩,z ⟨0,by simp [adjoin]⟩,hz.symm⟩
  · rintro ⟨_,⟨z,rfl⟩,m,rfl⟩
    refine ⟨Fin.cons m z,?_⟩
    simp only [adjoin,param,Fin.tail_cons]
    rfl

theorem adjoin_good {n : ℕ} {rs : List (ZRow n)} {p : Piece n} (hp : p.valid rs)
    {c : Cell n} (hc : c.good (p.domain rs)) : (adjoin p.ray c).good rs := by
  obtain ⟨ha,hvec,hi,hl⟩ := hc
  refine ⟨((slice_spec ..).1 ha).1,?_,?_,?_⟩
  · intro v hv; rcases List.mem_cons.mp hv with rfl|hv
    · exact hp.1
    · intro r hr
      exact hvec v hv r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  · apply hi.fin_cons
    intro hspan
    have hk : Submodule.span ℝ (Set.range (vectors c.rays))≤kernel p.normal := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨v,hm,he⟩ := vectors_mem c.rays i
      rw [he]
      exact ((slice_real ..).1 (rec_real (hvec v hm))).2
    have hz : realDot p.normal (realVec p.ray)=0 := hk hspan
    rw [real_dot] at hz
    exact hp.2 (by exact_mod_cast hz)
  · exact Nat.succ_le_of_lt (hl.trans_lt (dim_drop rs _ _ _ hp.1 hp.2))

def inRows {n : ℕ} (rs : List (ZRow n)) (x : Point n) := rs.all (fun r => sumZ r.coeff x≤r.rhs)
theorem inRows_spec {n : ℕ} (rs : List (ZRow n)) (x : Point n) : inRows rs x=true ↔ feasibleZ rs x := by
  simp only [inRows,List.all_eq_true,decide_eq_true_eq,feasibleZ,ZRow.holds]

/-- Integral endpoints of the real projection onto one coordinate. -/
def coordinateInterval {n : ℕ} (A : List (Inequality n)) (i : Fin n) : IntegerLineOptimizer.Interval :=
  IntegerLineOptimizer.domain ((projectReduced (graph A (axis i))).map
    (fun r => (⟨r.level,r.rhs⟩ : IntegerLineOptimizer.Row)))

theorem coordinateInterval_mem {n : ℕ} (A : List (Inequality n)) (i : Fin n)
    (x : Point n) (hx : inPoly A (rational x)) : (coordinateInterval A i).mem (x i) := by
  apply (IntegerLineOptimizer.domain_spec ..).2
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have hg := (graph_spec A (axis i) (rational x) (x i)).2 ⟨hx,axis_eval ..⟩
  exact (final_test ..).1 (reduced_forward _ hg) p hp

def intervalPoints : {n : ℕ} → (Fin n → ℤ × ℤ) → List (Point n)
  | 0,_ => [Fin.elim0]
  | _+1,I =>
    let rest := intervalPoints (Fin.tail I)
    (List.range ((I 0).2-(I 0).1+1).toNat).flatMap
      (fun (k : ℕ) => rest.map (Fin.cons ((I 0).1+(k:ℤ))))

theorem intervalPoints_mem {n : ℕ} (I : Fin n → ℤ × ℤ) (x : Point n)
    (hx : ∀ i, (I i).1 ≤ x i ∧ x i ≤ (I i).2) : x ∈ intervalPoints I := by
  induction n with
  | zero => exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ n ih =>
    obtain ⟨hl,hu⟩ := hx 0
    let k := (x 0-(I 0).1).toNat
    have hk : (I 0).1+(k:ℤ)=x 0 := by dsimp [k]; omega
    have hkr : k<((I 0).2-(I 0).1+1).toNat := by dsimp [k]; omega
    refine List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hkr,List.mem_map.mpr
      ⟨Fin.tail x,ih (Fin.tail I) (Fin.tail x) (fun i => hx i.succ),?_⟩⟩
    rw [hk,Fin.cons_self_tail]

def intervalBox {n : ℕ} (A : List (Inequality n)) (i : Fin n) : ℤ × ℤ :=
  let I := coordinateInterval A i
  match I.lower, I.upper with
  | some l,some u => (l,u)
  | _,_ => (-(flatRadius A:ℤ),flatRadius A)

theorem intervalBox_bounds {n : ℕ} (A : List (Inequality n)) (x : Point n)
    (hx : inPoly A (rational x)) (hb : ∀ i, |x i| ≤ (flatRadius A:ℤ)) (i : Fin n) :
    (intervalBox A i).1 ≤ x i ∧ x i ≤ (intervalBox A i).2 := by
  have hm := coordinateInterval_mem A i x hx
  have h := abs_le.mp (hb i)
  generalize he : coordinateInterval A i = I at *
  rcases I with ⟨lo,hi⟩
  cases lo <;> cases hi <;> simp only [intervalBox,he] <;> first | exact h | exact hm

def boundedCells {n : ℕ} (rs : List (ZRow n)) : List (Cell n) :=
  ((intervalPoints (intervalBox (rs.map asQ))).filter (inRows rs)).map fun a => ⟨a,[]⟩

def Specification {n : ℕ} (rs : List (ZRow n)) (cs : List (Cell n)) :=
  (∀ c∈cs, c.good rs) ∧ (∀ x, feasibleZ rs x ↔ ∃ c∈cs,c.contains x)

theorem bounded_spec {n : ℕ} (rs : List (ZRow n))
    (hn : direction (rs.map asQ) (choices n)=none) : Specification rs (boundedCells rs) := by
  constructor
  · intro c hc; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact ⟨(inRows_spec ..).1 (List.mem_filter.mp ha).2,by simp,(show LinearIndependent ℝ (fun i : Fin 0 => (i.elim0 : Fin n → ℝ)) from linearIndependent_empty_type),by simp⟩
  · intro x; constructor
    · intro hx
      obtain ⟨a,ha,t,he⟩ := flat_cover _ hn x ((asQ_spec ..).2 hx)
      have hax : a=x := by funext i; simpa [line] using congrFun he i
      subst a
      exact ⟨⟨x,[]⟩,List.mem_map.mpr ⟨x,List.mem_filter.mpr
        ⟨intervalPoints_mem _ x (intervalBox_bounds _ x ((asQ_spec ..).2 hx) ha),(inRows_spec ..).2 hx⟩,rfl⟩,Fin.elim0,rfl⟩
    · rintro ⟨c,hc,z,hz⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
      change a=x at hz
      exact hz ▸ ((inRows_spec ..).1 (List.mem_filter.mp ha).2)

def build {n : ℕ} : ℕ → List (ZRow n) → List (Cell n)
  | 0,rs => boundedCells rs
  | fuel+1,rs =>
    match direction (rs.map asQ) (choices n) with
    | none => boundedCells rs
    | some (k,d) => (pieces rs k (integral d)).flatMap fun p =>
      (build fuel (p.domain rs)).map (adjoin p.ray)

theorem build_spec {n : ℕ} (fuel : ℕ) (rs : List (ZRow n)) (h : dim rs≤fuel) :
    Specification rs (build fuel rs) := by
  induction fuel generalizing rs with
  | zero =>
    apply bounded_spec
    have hd := direction_spec (rs.map asQ) (choices n)
    cases hf : direction (rs.map asQ) (choices n) with
    | none => rfl
    | some kd =>
      obtain ⟨k,d⟩ := kd
      rw [hf] at hd
      have hr := integral_rec rs hd.1
      have hv : sumZ (unitRow k) (integral d)≠0 := by rw [unit_sum]; exact integral_ne hd.2
      have hlt := dim_drop rs _ _ 0 hr hv
      omega
  | succ fuel ih =>
    have hd := direction_spec (rs.map asQ) (choices n)
    cases hf : direction (rs.map asQ) (choices n) with
    | none => simpa only [build,hf] using bounded_spec rs hf
    | some kd =>
      obtain ⟨k,d⟩ := kd
      rw [hf] at hd
      let v := integral d
      have hr : recZ rs v := integral_rec rs hd.1
      have hk : v k≠0 := integral_ne hd.2
      have sub (p) (hp : p∈pieces rs k v) : Specification (p.domain rs) (build fuel (p.domain rs)) := by
        apply ih
        have hv := pieces_valid hr hk hp
        have hlt := dim_drop rs _ _ p.level hv.1 hv.2
        dsimp only [Piece.domain]; omega
      simp only [build,hf]
      constructor
      · intro c hc
        obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hc
        obtain ⟨child,hchild,rfl⟩ := List.mem_map.mp hm
        exact adjoin_good (pieces_valid hr hk hp) ((sub p hp).1 child hchild)
      · intro x; constructor
        · intro hx
          obtain ⟨p,hp,y,hy,m,he⟩ := branch_cover hx hr hk
          obtain ⟨c,hc,hz⟩ := ((sub p hp).2 y).1 hy
          exact ⟨_,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨c,hc,rfl⟩⟩,
            (adjoin_contains ..).2 ⟨y,hz,m,he⟩⟩
        · rintro ⟨c,hm,hc⟩
          obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hm
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
          obtain ⟨y,hz,m,rfl⟩ := (adjoin_contains ..).1 hc
          exact step_feasible (((slice_spec ..).1 (((sub p hp).2 y).2 ⟨t,ht,hz⟩)).1)
            (pieces_valid hr hk hp).1 m

theorem cleared_rec {n : ℕ} (A : List (Inequality n)) :
    recR (A.map clearRow)=realRecession A := by
  ext z
  simp only [recR_spec,List.forall_mem_map,realRecession,Set.mem_setOf_eq]
  apply forall_congr'; intro r
  apply forall_congr'; intro _
  let c : Fin (n+1) → ℚ := Fin.cons r.rhs r.coeff
  let D := denominator c
  have hD : 0<(D:ℝ) := by
    have hpos : 0<D := Finset.prod_pos (fun i _ => (c i).den_pos)
    exact_mod_cast hpos
  have he (i : Fin n) : (((clearRow r).coeff i:ℤ):ℝ)=(r.coeff i:ℝ)*(D:ℝ) := by
    have hh := integral_eq c i.succ
    exact_mod_cast hh
  change (∑ i, (((clearRow r).coeff i:ℤ):ℝ)*z i)≤0 ↔ _
  have hs : (∑ i, (((clearRow r).coeff i:ℤ):ℝ)*z i)=(∑ i,(r.coeff i:ℝ)*z i)*(D:ℝ) := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [he]; ring
  rw [hs]
  constructor
  · intro h
    by_contra! hp
    exact (not_lt_of_ge h) (mul_pos hp hD)
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg h hD.le

def cover {n : ℕ} (A : List (Inequality n)) : List (Cell n) := build n (A.map clearRow)

/-- Lemma 2.1, from the rational inequalities as given. Every returned cell
lies in the input polyhedron, its integer recession generators are independent
over the reals, and their number is bounded by the real recession dimension. -/
theorem cover_correct {n : ℕ} (A : List (Inequality n)) :
    (∀ c∈cover A, inPoly A (rational c.anchor) ∧ (∀ v∈c.rays, realVec v∈realRecession A) ∧
      LinearIndependent ℝ (vectors c.rays) ∧ c.rays.length≤rank A) ∧
    (∀ x : Point n, inPoly A (rational x) ↔ ∃ c∈cover A,c.contains x) := by
  have dh : dim (A.map clearRow)=rank A := congrArg
    (fun S : Set (Fin n → ℝ) => Module.finrank ℝ (Submodule.span ℝ S)) (cleared_rec A)
  have hb : rank A≤n := by
    unfold rank
    simpa using (Submodule.finrank_le (Submodule.span ℝ (realRecession A)))
  have hs := build_spec n (A.map clearRow) (dh.le.trans hb)
  have ha (x) : feasibleZ (A.map clearRow) x ↔ inPoly A (rational x) := by
    simp only [feasibleZ,List.forall_mem_map,clearRow_spec,inPoly]
  refine ⟨fun c hc => ?_,fun x => (ha x).symm.trans (hs.2 x)⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs.1 c hc
  exact ⟨(ha _).1 h₁,fun v hv => (cleared_rec A) ▸ (rec_real (h₂ v hv)),h₃,h₄.trans dh.le⟩

end IntegerMonoidCover
