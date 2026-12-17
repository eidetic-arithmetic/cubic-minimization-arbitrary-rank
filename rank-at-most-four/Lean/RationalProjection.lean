import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-! Exact Fourier–Motzkin projection for a rational system with one retained
parameter. The same elimination run projects its homogeneous recession system.
This gives explicit transverse bounds from a scalar linear functional. -/
namespace RationalProjection

structure Row (n : ℕ) where
  coeff : Fin n → ℚ
  level : ℚ
  rhs : ℚ

def dot {n : ℕ} (a x : Fin n → ℚ) := ∑ i, a i*x i
def Row.holds {n : ℕ} (r : Row n) (x : Fin n → ℚ) (t : ℚ) : Prop :=
  dot r.coeff x + r.level*t ≤ r.rhs

def feasible {n : ℕ} (rs : List (Row n)) (x : Fin n → ℚ) (t : ℚ) : Prop :=
  ∀ r ∈ rs, r.holds x t

def Row.hom {n : ℕ} (r : Row n) : Row n := {r with rhs := 0}
def Row.drop {n : ℕ} (r : Row (n+1)) : Row n := ⟨fun i => r.coeff i.succ,r.level,r.rhs⟩
def Row.bound {n : ℕ} (r : Row (n+1)) (x : Fin n → ℚ) (t : ℚ) : ℚ :=
  (r.rhs-(dot r.drop.coeff x+r.level*t))/r.coeff 0

def pair {n : ℕ} (p m : Row (n+1)) : Row n :=
  ⟨fun i => p.coeff i.succ/p.coeff 0-m.coeff i.succ/m.coeff 0,
   p.level/p.coeff 0-m.level/m.coeff 0,p.rhs/p.coeff 0-m.rhs/m.coeff 0⟩

def zeros {n : ℕ} (rs : List (Row (n+1))) := rs.filter fun r => r.coeff 0=0
def pos {n : ℕ} (rs : List (Row (n+1))) := rs.filter fun r => 0<r.coeff 0
def neg {n : ℕ} (rs : List (Row (n+1))) := rs.filter fun r => r.coeff 0<0

def step {n : ℕ} (rs : List (Row (n+1))) : List (Row n) :=
  (zeros rs).map Row.drop ++ (pos rs).flatMap fun p => (neg rs).map (pair p)

theorem cons_test {n : ℕ} (r : Row (n+1)) (x : Fin n → ℚ) (t z : ℚ) :
    r.holds (Fin.cons z x) t ↔ r.coeff 0*z+(dot r.drop.coeff x+r.level*t)≤r.rhs := by
  simp only [Row.holds,dot,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Row.drop,add_assoc]

theorem positive_test {n : ℕ} (r : Row (n+1)) (x : Fin n → ℚ) (t z : ℚ) (h : 0<r.coeff 0) :
    r.holds (Fin.cons z x) t ↔ z≤r.bound x t := by
  rw [cons_test,Row.bound,le_div_iff₀ h,mul_comm z]; constructor <;> intro h' <;> linarith

theorem negative_test {n : ℕ} (r : Row (n+1)) (x : Fin n → ℚ) (t z : ℚ) (h : r.coeff 0<0) :
    r.holds (Fin.cons z x) t ↔ r.bound x t≤z := by
  rw [cons_test,Row.bound,div_le_iff_of_neg h,mul_comm z]; constructor <;> intro h' <;> linarith

theorem zero_test {n : ℕ} (r : Row (n+1)) (x : Fin n → ℚ) (t z : ℚ) (h : r.coeff 0=0) :
    r.holds (Fin.cons z x) t ↔ r.drop.holds x t := by
  rw [cons_test,h]; simp [Row.holds,Row.drop]

theorem pair_test {n : ℕ} (p m : Row (n+1)) (x : Fin n → ℚ) (t : ℚ) :
    (pair p m).holds x t ↔ m.bound x t ≤ p.bound x t := by
  have h (r : Row (n+1)) :
      (∑ i : Fin n, r.coeff i.succ/r.coeff 0*x i) = (dot r.drop.coeff x)/r.coeff 0 := by
    simp only [dot,Row.drop,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl; intros; ring
  simp only [Row.holds,pair,Row.bound,dot,sub_mul,Finset.sum_sub_distrib,h]
  simp only [dot,Row.drop,sub_div,add_div,div_eq_mul_inv]
  constructor <;> intro ht <;> linarith only [ht]

def liftValue (ls us : List ℚ) : ℚ :=
  match ls with
  | [] => us.foldr min 0
  | a::as => as.foldr max a

theorem liftValue_spec (ls us : List ℚ) (h : ∀ l ∈ ls, ∀ u ∈ us, l ≤ u) :
    (∀ l ∈ ls, l ≤ liftValue ls us) ∧ (∀ u ∈ us, liftValue ls us ≤ u) := by
  have hmin (s : List ℚ) (t : ℚ) : ∀ u ∈ s, s.foldr min t ≤ u := by
    induction s with
    | nil => simp
    | cons a tl ih => simp only [List.foldr_cons,List.mem_cons,forall_eq_or_imp]
                      exact ⟨min_le_left _ _,fun u hu => (min_le_right _ _).trans (ih u hu)⟩
  have hmax (s : List ℚ) (t : ℚ) :
      t ≤ s.foldr max t ∧ (∀ l ∈ s, l ≤ s.foldr max t) ∧
      ∀ u, t≤u → (∀ l ∈ s, l≤u) → s.foldr max t≤u := by
    induction s with
    | nil => simp
    | cons a tl ih =>
      simp only [List.foldr_cons,List.mem_cons,forall_eq_or_imp]
      exact ⟨ih.1.trans (le_max_right _ _), ⟨le_max_left _ _,fun l hl =>
        (ih.2.1 l hl).trans (le_max_right _ _)⟩,fun u ht all =>
        max_le all.1 (ih.2.2 u ht all.2)⟩
  cases ls with
  | nil => exact ⟨by simp,hmin us 0⟩
  | cons a tl =>
    simp only [liftValue,List.mem_cons,forall_eq_or_imp]
    exact ⟨⟨(hmax tl a).1,(hmax tl a).2.1⟩,fun u hu =>
      (hmax tl a).2.2 u (h a (.head _) u hu) (fun l hl => h l (.tail _ hl) u hu)⟩

def liftHead {n : ℕ} (rs : List (Row (n+1))) (x : Fin n → ℚ) (t : ℚ) :=
  liftValue ((neg rs).map fun r => r.bound x t) ((pos rs).map fun r => r.bound x t)

theorem step_forward {n : ℕ} {rs : List (Row (n+1))} {x : Fin n → ℚ} {t z : ℚ}
    (hx : feasible rs (Fin.cons z x) t) : feasible (step rs) x t := by
  intro r hr
  rcases List.mem_append.mp hr with hz | hp
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    have h : a ∈ rs ∧ a.coeff 0=0 := by simpa [zeros] using ha
    exact (zero_test _ _ _ _ h.2).1 (hx _ h.1)
  · obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    have h₁ : a ∈ rs ∧ 0<a.coeff 0 := by simpa [pos] using ha
    have h₂ : b ∈ rs ∧ b.coeff 0<0 := by simpa [neg] using hb
    exact (pair_test ..).2 (((negative_test _ _ _ _ h₂.2).1 (hx _ h₂.1)).trans
      ((positive_test _ _ _ _ h₁.2).1 (hx _ h₁.1)))

theorem step_backward {n : ℕ} {rs : List (Row (n+1))} {x : Fin n → ℚ} {t : ℚ}
    (hx : feasible (step rs) x t) : feasible rs (Fin.cons (liftHead rs x t) x) t := by
  have h := liftValue_spec ((neg rs).map fun r => r.bound x t) ((pos rs).map fun r => r.bound x t)
  have hh := h (by
    intro l hl u hu
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
    exact (pair_test ..).1 (hx _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_,hp,List.mem_map.mpr ⟨_,hm,rfl⟩⟩))))
  intro r hr
  rcases lt_trichotomy (r.coeff 0) 0 with hn | hz | hp
  · apply (negative_test _ _ _ _ hn).2
    exact hh.1 _ (List.mem_map.mpr ⟨r,by simp [neg,hr,hn],rfl⟩)
  · apply (zero_test _ _ _ _ hz).2
    exact hx _ (List.mem_append_left _ (List.mem_map.mpr ⟨r,by simp [zeros,hr,hz],rfl⟩))
  · apply (positive_test _ _ _ _ hp).2
    exact hh.2 _ (List.mem_map.mpr ⟨r,by simp [pos,hr,hp],rfl⟩)

def project : {n : ℕ} → List (Row n) → List (Row 0)
  | 0, rs => rs
  | _+1, rs => project (step rs)

def liftPoint : {n : ℕ} → List (Row n) → ℚ → (Fin n → ℚ)
  | 0, _, _ => Fin.elim0
  | _+1, rs, t =>
    let x := liftPoint (step rs) t
    Fin.cons (liftHead rs x t) x

theorem project_forward {n : ℕ} (rs : List (Row n)) {x : Fin n → ℚ} {t : ℚ}
    (hx : feasible rs x t) : feasible (project rs) Fin.elim0 t := by
  induction n with
  | zero => simpa only [Subsingleton.elim x (Fin.elim0 : Fin 0 → ℚ)] using hx
  | succ n ih =>
    apply ih (step rs)
    apply step_forward (z := x 0) (x := Fin.tail x)
    simpa only [Fin.cons_self_tail] using hx

theorem project_backward {n : ℕ} (rs : List (Row n)) {t : ℚ}
    (h : feasible (project rs) Fin.elim0 t) : feasible rs (liftPoint rs t) t := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_backward (ih (step rs) h)

theorem project_iff {n : ℕ} (rs : List (Row n)) (t : ℚ) :
    feasible (project rs) Fin.elim0 t ↔ ∃ x, feasible rs x t :=
  ⟨fun h => ⟨_,project_backward rs h⟩,fun ⟨_,h⟩ => project_forward rs h⟩

theorem step_hom {n : ℕ} (rs : List (Row (n+1))) :
    step (rs.map Row.hom) = (step rs).map Row.hom := by
  have hzero : zeros (rs.map Row.hom)=(zeros rs).map Row.hom := by
    simp [zeros,List.filter_map,Function.comp_def,Row.hom]
  have hpos : pos (rs.map Row.hom)=(pos rs).map Row.hom := by
    simp [pos,List.filter_map,Function.comp_def,Row.hom]
  have hneg : neg (rs.map Row.hom)=(neg rs).map Row.hom := by
    simp [neg,List.filter_map,Function.comp_def,Row.hom]
  simp only [step,hzero,hpos,hneg,List.map_append,List.map_map,List.flatMap_map,List.map_flatMap,
    Function.comp_def]
  congr 1
  simp [List.map_map,Function.comp_def,pair,Row.hom]

theorem project_hom {n : ℕ} (rs : List (Row n)) :
    project (rs.map Row.hom) = (project rs).map Row.hom := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [project,step_hom,ih]



theorem final_test (rs : List (Row 0)) (t : ℚ) :
    feasible rs Fin.elim0 t ↔ ∀ r ∈ rs, r.level*t≤r.rhs := by simp [feasible,Row.holds,dot]

/-- Parallel inequalities with identical left sides retain their stronger right side. -/
def insertRow {n : ℕ} (r : Row n) : List (Row n) → List (Row n)
  | [] => [r]
  | s::rs =>
    if r.coeff=s.coeff ∧ r.level=s.level then (if r.rhs≤s.rhs then r else s)::rs
    else s::insertRow r rs

theorem insertRow_spec {n : ℕ} (r : Row n) (rs : List (Row n)) (x : Fin n → ℚ) (t : ℚ) :
    feasible (insertRow r rs) x t ↔ r.holds x t ∧ feasible rs x t := by
  induction rs with
  | nil => simp [insertRow,feasible]
  | cons s rs ih =>
    by_cases h : r.coeff=s.coeff ∧ r.level=s.level
    · rw [insertRow,if_pos h]
      simp only [feasible,List.forall_mem_cons,Row.holds,h.1,h.2]
      split <;> rename_i hb <;> try simp only [h.1,h.2]
      · constructor <;> intro z
        · exact ⟨z.1,z.1.trans hb,z.2⟩
        · exact ⟨z.1,z.2.2⟩
      · constructor <;> intro z
        · exact ⟨z.1.trans (le_of_not_ge hb),z.1,z.2⟩
        · exact z.2
    · rw [insertRow,if_neg h]
      change (∀ p∈s::insertRow r rs,_) ↔ _
      simp only [feasible,List.forall_mem_cons] at ih ⊢
      rw [ih]; tauto

def prune {n : ℕ} (rs : List (Row n)) := rs.foldr insertRow []

theorem prune_spec {n : ℕ} (rs : List (Row n)) (x : Fin n → ℚ) (t : ℚ) :
    feasible (prune rs) x t ↔ feasible rs x t := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change feasible (insertRow r (prune rs)) x t ↔ _
    rw [insertRow_spec,ih]; simp [feasible]

def projectReduced : {n : ℕ} → List (Row n) → List (Row 0)
  | 0,rs => rs
  | _+1,rs => projectReduced (prune (step rs))

def liftReduced : {n : ℕ} → List (Row n) → ℚ → (Fin n → ℚ)
  | 0,_,_ => Fin.elim0
  | _+1,rs,t =>
    let x := liftReduced (prune (step rs)) t
    Fin.cons (liftHead rs x t) x

theorem reduced_forward {n : ℕ} (rs : List (Row n)) {x : Fin n → ℚ} {t : ℚ}
    (h : feasible rs x t) : feasible (projectReduced rs) Fin.elim0 t := by
  induction n with
  | zero => simpa only [Subsingleton.elim x (Fin.elim0 : Fin 0 → ℚ)] using h
  | succ n ih =>
    apply ih (prune (step rs)) ((prune_spec _ (Fin.tail x) t).2 ?_)
    apply step_forward (z:=x 0)
    simpa only [Fin.cons_self_tail] using h

theorem reduced_backward {n : ℕ} (rs : List (Row n)) {t : ℚ}
    (h : feasible (projectReduced rs) Fin.elim0 t) : feasible rs (liftReduced rs t) t := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_backward ((prune_spec ..).1 (ih (prune (step rs)) h))

def witness {n : ℕ} (rs : List (Row n)) (t : ℚ) : Option (Fin n → ℚ) :=
  if (projectReduced rs).all (fun r => decide (r.level*t ≤ r.rhs))
  then some (liftReduced rs t) else none

theorem witness_spec {n : ℕ} (rs : List (Row n)) (t : ℚ) :
    match witness rs t with
    | some x => feasible rs x t
    | none => ¬∃ x, feasible rs x t := by
  by_cases h : ((projectReduced rs).all (fun r => decide (r.level*t ≤ r.rhs))) = true
  · rw [witness,if_pos h]
    apply reduced_backward
    exact (final_test ..).2 (by simpa using h)
  · rw [witness,if_neg h]
    intro hx; apply h
    obtain ⟨x,hh⟩ := hx
    simpa using (final_test ..).1 (reduced_forward rs hh)

def budget (rs : List (Row 0)) : ℚ := (rs.map fun r => |r.rhs/r.level|).sum

theorem budget_nonneg (rs : List (Row 0)) : 0 ≤ budget rs := by
  induction rs with
  | nil => simp [budget]
  | cons r rs ih => exact add_nonneg (abs_nonneg _) ih

theorem le_budget {rs : List (Row 0)} {r : Row 0} (hr : r ∈ rs) :
    |r.rhs/r.level| ≤ budget rs := by
  induction rs with
  | nil => cases hr
  | cons a rs ih =>
    rcases List.mem_cons.mp hr with rfl | hm
    · exact le_add_of_nonneg_right (budget_nonneg rs)
    · exact (ih hm).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem transverse_bound {n : ℕ} (rs : List (Row n))
    (hrec : ∀ x t, feasible (rs.map Row.hom) x t → t=0) {x : Fin n → ℚ} {t : ℚ}
    (hx : feasible rs x t) : |t| ≤ budget (project rs) := by
  have excludes (q : ℚ) (hq : q ≠ 0) : ¬∀ r ∈ project rs, r.level*q≤0 := by
    intro hall
    apply hq
    apply hrec (liftPoint (rs.map Row.hom) q) q
    apply project_backward
    rw [project_hom,final_test]
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact hall s hs
  obtain ⟨p,hp,hp'⟩ : ∃ r ∈ project rs, 0<r.level := by
    by_contra! h
    exact excludes 1 one_ne_zero (fun r hr => by simpa using h r hr)
  obtain ⟨m,hm,hm'⟩ : ∃ r ∈ project rs, r.level<0 := by
    by_contra! h
    exact excludes (-1) (by norm_num) (fun r hr => by simpa using h r hr)
  have h := (final_test ..).1 (project_forward rs hx)
  have hu : t≤p.rhs/p.level := (le_div_iff₀ hp').2 (by simpa [mul_comm] using h p hp)
  have hl : m.rhs/m.level≤t := (div_le_iff_of_neg hm').2 (by simpa [mul_comm] using h m hm)
  apply abs_le.mpr
  exact ⟨(neg_le_neg (le_budget hm)).trans ((neg_abs_le _).trans hl),
    hu.trans ((le_abs_self _).trans (le_budget hp))⟩

structure Inequality (n : ℕ) where
  coeff : Fin n → ℚ
  rhs : ℚ

def inPoly {n : ℕ} (A : List (Inequality n)) (x : Fin n → ℚ) :=
  ∀ r ∈ A, dot r.coeff x ≤ r.rhs

def inRec {n : ℕ} (A : List (Inequality n)) (x : Fin n → ℚ) :=
  ∀ r ∈ A, dot r.coeff x ≤ 0

def graph {n : ℕ} (A : List (Inequality n)) (v : Fin n → ℚ) : List (Row n) :=
  (A.map fun r => ⟨r.coeff,0,r.rhs⟩) ++ [⟨v,-1,0⟩,⟨fun i => -v i,1,0⟩]

theorem graph_spec {n : ℕ} (A : List (Inequality n)) (v x : Fin n → ℚ) (t : ℚ) :
    feasible (graph A v) x t ↔ inPoly A x ∧ dot v x = t := by
  have hn : dot (fun i => -v i) x = -dot v x := by simp [dot,Finset.sum_neg_distrib]
  simp only [feasible,graph,inPoly,List.forall_mem_append,List.forall_mem_map,
    List.forall_mem_cons,List.forall_mem_nil,and_true,Row.holds,zero_mul,add_zero,
    hn,neg_one_mul,one_mul]
  constructor
  · rintro ⟨h,l,u⟩; exact ⟨h, by linarith⟩
  · rintro ⟨h,rfl⟩; simpa using h

def homogeneous {n : ℕ} (A : List (Inequality n)) : List (Inequality n) :=
  A.map fun r => {r with rhs := 0}

theorem graph_hom {n : ℕ} (A : List (Inequality n)) (v : Fin n → ℚ) :
    (graph A v).map Row.hom=graph (homogeneous A) v := by
  simp [graph,homogeneous,Row.hom,Function.comp_def]

theorem homogeneous_spec {n : ℕ} (A : List (Inequality n)) (x : Fin n → ℚ) :
    inPoly (homogeneous A) x ↔ inRec A x := by simp [inPoly,homogeneous,inRec]

def width {n : ℕ} (A : List (Inequality n)) (v : Fin n → ℚ) : ℚ := budget (project (graph A v))

theorem width_spec {n : ℕ} (A : List (Inequality n)) (v : Fin n → ℚ)
    (hz : ∀ d, inRec A d → dot v d=0) {x : Fin n → ℚ} (hx : inPoly A x) :
    |dot v x| ≤ width A v := by
  apply transverse_bound (graph A v) _ ((graph_spec ..).2 ⟨hx,rfl⟩)
  intro d t hd
  rw [graph_hom,graph_spec,homogeneous_spec] at hd
  exact hd.2.symm.trans (hz _ hd.1)

end RationalProjection
