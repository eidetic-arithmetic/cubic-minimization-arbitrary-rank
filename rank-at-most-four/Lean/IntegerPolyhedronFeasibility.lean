import OneRecessionDirection

/-! Exact integer feasibility of rational H-polyhedra in every dimension.
After fixing the other coordinates modulo a common multiple of the coefficients
of the eliminated variable, every floor and ceiling is an integral affine form.
Integer Fourier–Motzkin elimination and witness reconstruction then apply. -/
namespace IntegerPolyhedronFeasibility
open CubicPolyhedra RationalProjection

structure ZRow (n : ℕ) where
  coeff : Point n
  rhs : ℤ

def sumZ {n : ℕ} (a x : Point n) : ℤ := ∑ i, a i*x i
def ZRow.holds {n : ℕ} (r : ZRow n) (x : Point n) := sumZ r.coeff x≤r.rhs
def feasibleZ {n : ℕ} (rs : List (ZRow n)) (x : Point n) := ∀ r∈rs, r.holds x

def clearRow {n : ℕ} (r : Inequality n) : ZRow n :=
  let a := OneRecessionDirection.integral (Fin.cons r.rhs r.coeff)
  ⟨fun i => a i.succ,a 0⟩

theorem clearRow_spec {n : ℕ} (r : Inequality n) (x : Point n) :
    (clearRow r).holds x ↔ dot r.coeff (rational x)≤r.rhs := by
  let a : Fin (n+1) → ℚ := Fin.cons r.rhs r.coeff
  let D : ℚ := OneRecessionDirection.denominator a
  have hD : 0<D := by
    change 0<((∏ i, (a i).den : ℕ):ℚ)
    exact_mod_cast Finset.prod_pos (s:=Finset.univ) (fun i _ => (a i).den_pos)
  have he : (sumZ (clearRow r).coeff x : ℚ)=dot r.coeff (rational x)*D := by
    simp only [sumZ,clearRow,Int.cast_sum,Int.cast_mul,OneRecessionDirection.integral_eq,
      Fin.cons_succ,dot,rational,Finset.sum_mul]
    apply Finset.sum_congr rfl; intros; ring
  have hr : ((clearRow r).rhs:ℚ)=r.rhs*D := by
    change ((OneRecessionDirection.integral a 0 : ℤ):ℚ)=_
    rw [OneRecessionDirection.integral_eq]; rfl
  unfold ZRow.holds
  have hcast : sumZ (clearRow r).coeff x≤(clearRow r).rhs ↔
      (sumZ (clearRow r).coeff x:ℚ)≤((clearRow r).rhs:ℚ) := by exact_mod_cast Iff.rfl
  rw [hcast,he,hr,mul_le_mul_iff_of_pos_right hD]

def period {n : ℕ} (rs : List (ZRow (n+1))) : ℤ :=
  ((rs.map fun r => max 1 (r.coeff 0).natAbs).prod : ℕ)

theorem period_pos {n : ℕ} (rs : List (ZRow (n+1))) : 0<period rs := by
  induction rs with
  | nil => exact Int.zero_lt_one
  | cons r rs ih =>
    change 0<((max 1 (r.coeff 0).natAbs:ℕ):ℤ)*period rs
    exact mul_pos (by exact_mod_cast (show 0<max 1 (r.coeff 0).natAbs by omega)) ih

theorem divides_period {n : ℕ} {rs : List (ZRow (n+1))} {r} (hr : r∈rs) (h : r.coeff 0≠0) :
    r.coeff 0 ∣ period rs := by
  have hm : max 1 (r.coeff 0).natAbs∈rs.map (fun r => max 1 (r.coeff 0).natAbs) :=
    List.mem_map.mpr ⟨r,hr,rfl⟩
  have ha : 1≤(r.coeff 0).natAbs := (Int.natAbs_pos.mpr h)
  have hd := List.dvd_prod hm
  rw [max_eq_right ha] at hd
  change _ ∣ ((_:ℕ):ℤ)
  apply Int.natAbs_dvd_natAbs.mp
  exact hd

def expand {n : ℕ} (D : ℤ) (u z : Point n) : Point n := fun i => u i + D*z i

theorem sum_expand {n : ℕ} (c u z : Point n) (D : ℤ) :
    sumZ c (expand D u z)=sumZ c u+D*sumZ c z := by
  simp only [sumZ,expand,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intros; ring

def tailZ {n : ℕ} (r : ZRow (n+1)) : Point n := fun i => r.coeff i.succ

def cst {n : ℕ} (r : ZRow (n+1)) (u : Point n) := r.rhs-sumZ (tailZ r) u

/-- An affine form written as a constant minus a dot product. -/
structure Bound (n : ℕ) where
  coeff : Point n
  base : ℤ
def Bound.val {n : ℕ} (b : Bound n) (z : Point n) := b.base - sumZ b.coeff z

def upper {n : ℕ} (r : ZRow (n+1)) (D : ℤ) (u : Point n) : Bound n :=
  ⟨fun i => D/(r.coeff 0)*tailZ r i,cst r u/(r.coeff 0)⟩

def lower {n : ℕ} (r : ZRow (n+1)) (D : ℤ) (u : Point n) : Bound n :=
  ⟨fun i => D/(r.coeff 0)*tailZ r i,-(cst r u/(-(r.coeff 0)))⟩

def flat {n : ℕ} (r : ZRow (n+1)) (D : ℤ) (u : Point n) : ZRow n :=
  ⟨fun i => D*tailZ r i,cst r u⟩

theorem sum_scale {n : ℕ} (a z : Point n) (k : ℤ) :
    sumZ (fun i => k*a i) z=k*sumZ a z := by
  simp only [sumZ,Finset.mul_sum,mul_assoc]

theorem row_expanded {n : ℕ} (r : ZRow (n+1)) (D k : ℤ) (u z : Point n) :
    r.holds (Fin.cons k (expand D u z)) ↔ r.coeff 0*k+D*sumZ (tailZ r) z≤cst r u := by
  change (∑ i, r.coeff i * (Fin.cons k (expand D u z) : Point (n+1)) i)≤r.rhs ↔ _
  rw [Fin.sum_univ_succ]
  change r.coeff 0*k+sumZ (tailZ r) (expand D u z)≤r.rhs ↔ _
  rw [sum_expand]; unfold cst; omega

theorem upper_spec {n : ℕ} (r : ZRow (n+1)) (D k : ℤ) (u z : Point n)
    (ha : 0<r.coeff 0) (hd : r.coeff 0∣D) :
    r.holds (Fin.cons k (expand D u z)) ↔ k≤(upper r D u).val z := by
  rw [row_expanded]
  simp only [upper,Bound.val,sum_scale,le_sub_iff_add_le,Int.le_ediv_iff_mul_le ha,add_mul]
  have h := Int.ediv_mul_cancel hd
  rw [show D/r.coeff 0*sumZ (tailZ r) z*r.coeff 0=D*sumZ (tailZ r) z by
    rw [mul_right_comm,h]]
  rw [mul_comm k]

theorem lower_spec {n : ℕ} (r : ZRow (n+1)) (D k : ℤ) (u z : Point n)
    (ha : r.coeff 0<0) (hd : r.coeff 0∣D) :
    r.holds (Fin.cons k (expand D u z)) ↔ (lower r D u).val z≤k := by
  rw [row_expanded]
  have hh : 0< -r.coeff 0 := by omega
  have h := Int.ediv_mul_cancel hd
  simp only [lower,Bound.val,sum_scale]
  rw [show -(cst r u/(-r.coeff 0))-(D/r.coeff 0)*sumZ (tailZ r) z≤k ↔
    -(k+(D/r.coeff 0)*sumZ (tailZ r) z)≤cst r u/(-r.coeff 0) by omega,
    Int.le_ediv_iff_mul_le hh,neg_mul_neg,add_mul,mul_comm k,
    show D/r.coeff 0*sumZ (tailZ r) z*r.coeff 0=D*sumZ (tailZ r) z by rw [mul_right_comm,h]]

theorem flat_spec {n : ℕ} (r : ZRow (n+1)) (D k : ℤ) (u z : Point n)
    (ha : r.coeff 0=0) :
    r.holds (Fin.cons k (expand D u z)) ↔ (flat r D u).holds z := by
  rw [row_expanded]; simp [flat,ZRow.holds,sum_scale,ha]

def compareBounds {n : ℕ} (l h : Bound n) : ZRow n :=
  ⟨fun i => h.coeff i-l.coeff i,h.base-l.base⟩
theorem compare_spec {n : ℕ} (l h : Bound n) (z : Point n) :
    (compareBounds l h).holds z ↔ l.val z≤h.val z := by
  simp only [compareBounds,ZRow.holds,Bound.val,sumZ,sub_mul,Finset.sum_sub_distrib]
  omega

def lows {n : ℕ} (rs : List (ZRow (n+1))) (u : Point n) :=
  (rs.filter (fun r => r.coeff 0<0)).map (fun r => lower r (period rs) u)
def highs {n : ℕ} (rs : List (ZRow (n+1))) (u : Point n) :=
  (rs.filter (fun r => 0<r.coeff 0)).map (fun r => upper r (period rs) u)
def flats {n : ℕ} (rs : List (ZRow (n+1))) (u : Point n) :=
  (rs.filter (fun r => r.coeff 0=0)).map (fun r => flat r (period rs) u)
def eliminate {n : ℕ} (rs : List (ZRow (n+1))) (u : Point n) : List (ZRow n) :=
  flats rs u ++ (lows rs u).flatMap (fun l => (highs rs u).map (compareBounds l))

theorem fiber {n : ℕ} (rs : List (ZRow (n+1))) (u z : Point n) (k : ℤ) :
    feasibleZ rs (Fin.cons k (expand (period rs) u z)) ↔
      feasibleZ (flats rs u) z ∧ (∀ l∈lows rs u,l.val z≤k) ∧ (∀ h∈highs rs u,k≤h.val z) := by
  simp only [feasibleZ,flats,lows,highs,List.forall_mem_map,List.forall_mem_filter,
    decide_eq_true_eq]
  constructor
  · intro H
    exact ⟨fun r hr ha => (flat_spec _ _ _ _ _ ha).1 (H r hr),fun r hr ha =>
      (lower_spec _ _ _ _ _ ha (divides_period hr ha.ne)).1 (H r hr),fun r hr ha =>
      (upper_spec _ _ _ _ _ ha (divides_period hr ha.ne')).1 (H r hr)⟩
  · rintro ⟨hf,hl,hh⟩ r hr
    rcases lt_trichotomy (r.coeff 0) 0 with ha|ha|ha
    · exact (lower_spec _ _ _ _ _ ha (divides_period hr ha.ne)).2 (hl r hr ha)
    · exact (flat_spec _ _ _ _ _ ha).2 (hf r hr ha)
    · exact (upper_spec _ _ _ _ _ ha (divides_period hr ha.ne')).2 (hh r hr ha)

theorem elimination {n : ℕ} (rs : List (ZRow (n+1))) (u z : Point n) :
    feasibleZ (eliminate rs u) z ↔ feasibleZ (flats rs u) z ∧
      ∀ l∈lows rs u, ∀ h∈highs rs u,l.val z≤h.val z := by
  simp only [feasibleZ,eliminate,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map,compare_spec]

def selectBound (ls hs : List ℤ) : ℤ :=
  match ls with
  | [] => hs.foldr min 0
  | l::ls => ls.foldr max l

theorem select_spec (ls hs : List ℤ) (hh : ∀ l∈ls,∀ h∈hs,l≤h) :
    (∀ l∈ls,l≤selectBound ls hs) ∧ (∀ h∈hs,selectBound ls hs≤h) := by
  have low (s : List ℤ) (a : ℤ) : ∀ h∈s,s.foldr min a≤h := by
    induction s with
    | nil => simp
    | cons h hs ih => simp only [List.foldr_cons,List.mem_cons,forall_eq_or_imp]
                      exact ⟨min_le_left ..,fun v hv => (min_le_right ..).trans (ih v hv)⟩
  have high (s : List ℤ) (a : ℤ) : a≤s.foldr max a ∧ (∀ l∈s,l≤s.foldr max a) ∧
      ∀ h,a≤h→(∀ l∈s,l≤h)→s.foldr max a≤h := by
    induction s with
    | nil => simp
    | cons l ls ih =>
      simp only [List.foldr_cons,List.mem_cons,forall_eq_or_imp]
      exact ⟨ih.1.trans (le_max_right ..),⟨le_max_left ..,fun v hv =>
        (ih.2.1 v hv).trans (le_max_right ..)⟩,fun h ha hl => max_le hl.1 (ih.2.2 h ha hl.2)⟩
  cases ls with
  | nil => exact ⟨by simp,low hs 0⟩
  | cons a ls =>
    simp only [selectBound,List.mem_cons,forall_eq_or_imp]
    exact ⟨⟨(high ls a).1,(high ls a).2.1⟩,fun h hm =>
      (high ls a).2.2 h (hh _ (.head _) _ hm) (fun l hl => hh _ (.tail _ hl) _ hm)⟩

def liftPoint {n : ℕ} (rs : List (ZRow (n+1))) (u z : Point n) : Point (n+1) :=
  Fin.cons (selectBound ((lows rs u).map (fun l => l.val z)) ((highs rs u).map (fun h => h.val z)))
    (expand (period rs) u z)

theorem lift_spec {n : ℕ} (rs : List (ZRow (n+1))) (u z : Point n)
    (hf : feasibleZ (eliminate rs u) z) : feasibleZ rs (liftPoint rs u z) := by
  obtain ⟨hz,h⟩ := (elimination rs u z).1 hf
  have hs := select_spec ((lows rs u).map (fun l => l.val z)) ((highs rs u).map (fun h => h.val z))
    (by simpa only [List.forall_mem_map] using h)
  exact (fiber ..).2 ⟨hz,by simpa only [List.forall_mem_map] using hs.1,
    by simpa only [List.forall_mem_map] using hs.2⟩

def residues (n : ℕ) (D : ℤ) :=
  (boxPoints n D.natAbs).filter (fun u => ∀ i, 0≤u i ∧ u i<D)

theorem residue_cover {n : ℕ} (rs : List (ZRow (n+1))) (x : Point (n+1)) (hx : feasibleZ rs x) :
    ∃ u∈residues n (period rs), ∃ z, feasibleZ (eliminate rs u) z := by
  let D := period rs
  let u : Point n := fun i => x i.succ % D
  let z : Point n := fun i => x i.succ / D
  have hd : 0<D := period_pos rs
  have hu (i) : 0≤u i ∧ u i<D := ⟨Int.emod_nonneg _ hd.ne',Int.emod_lt_of_pos _ hd⟩
  have hb : u∈boxPoints n D.natAbs := (boxPoints_spec _).2 (fun i => by
    rw [abs_of_nonneg (hu i).1,Int.natCast_natAbs,abs_of_nonneg hd.le]; exact (hu i).2.le)
  have he : Fin.cons (x 0) (expand D u z)=x := by
    funext i; refine Fin.cases rfl (fun j => ?_) i
    exact Int.emod_add_ediv _ _
  refine ⟨u,List.mem_filter.mpr ⟨hb,by simpa using hu⟩,z,?_⟩
  have hf := (fiber rs u z (x 0)).1 (he ▸ hx)
  exact (elimination rs u z).2 ⟨hf.1,fun l hl h hh => (hf.2.1 _ hl).trans (hf.2.2 _ hh)⟩

def solveZ : (n : ℕ) → List (ZRow n) → Option (Point n)
  | 0,rs => if rs.all (fun r => 0≤r.rhs) then some Fin.elim0 else none
  | n+1,rs => (residues n (period rs)).findSome? (fun u =>
      (solveZ n (eliminate rs u)).map (liftPoint rs u))

theorem solveZ_sound (n : ℕ) (rs : List (ZRow n)) {x} (hx : solveZ n rs=some x) : feasibleZ rs x := by
  induction n with
  | zero =>
    simp only [solveZ] at hx
    split at hx <;> rename_i h
    · intro r hr; simpa [ZRow.holds,sumZ] using of_decide_eq_true ((List.all_eq_true.mp h) r hr)
    · contradiction
  | succ n ih =>
    simp only [solveZ] at hx
    obtain ⟨u,_,hu⟩ := List.exists_of_findSome?_eq_some hx
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hu
    exact lift_spec rs u z (ih _ hz)

theorem solveZ_complete (n : ℕ) (rs : List (ZRow n)) (x : Point n) (hx : feasibleZ rs x) :
    (solveZ n rs).isSome=true := by
  induction n with
  | zero =>
    have hh : rs.all (fun r => decide (0≤r.rhs))=true := List.all_eq_true.mpr
      (fun r hr => decide_eq_true (by simpa [ZRow.holds,sumZ] using hx r hr))
    simp [solveZ,hh]
  | succ n ih =>
    obtain ⟨u,hu,z,hz⟩ := residue_cover rs x hx
    have ha := ih _ z hz
    cases hs : solveZ (n+1) rs with
    | some w => rfl
    | none =>
      simp only [solveZ,List.findSome?_eq_none_iff] at hs
      have he := hs u hu
      cases hg : solveZ n (eliminate rs u) <;> simp [hg] at ha he

def solve {n : ℕ} (rs : List (Inequality n)) : Option (Point n) := solveZ n (rs.map clearRow)

theorem solve_correct {n : ℕ} (rs : List (Inequality n)) :
    match solve rs with
    | some x => inPoly rs (rational x)
    | none => ¬∃ x : Point n, inPoly rs (rational x) := by
  have h (x : Point n) : feasibleZ (rs.map clearRow) x ↔ inPoly rs (rational x) := by
    simp only [feasibleZ,List.forall_mem_map,clearRow_spec,inPoly]
  unfold solve
  cases he : solveZ n (rs.map clearRow) with
  | some x => exact (h x).1 (solveZ_sound _ _ he)
  | none =>
    rintro ⟨x,hx⟩
    have := solveZ_complete _ _ x ((h x).2 hx)
    simp [he] at this

end IntegerPolyhedronFeasibility
