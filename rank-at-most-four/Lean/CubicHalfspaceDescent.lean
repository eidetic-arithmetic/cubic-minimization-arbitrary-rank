import CubicBeyondThree

/-! Recognize a domination by a halfspace using unrestricted quadratic integer minima. -/
namespace CubicHalfspaceDescent
open CubicPolyhedra RationalProjection TernarySlices OneRecessionDirection IntegerLineOptimizer
open CubicDifferences QuadraticPullback
variable {n : ℕ}
structure Step (n : ℕ) where
  normal : Point n
  direction : Point n
  bound : ℤ
def height (a x : Point n) : ℤ := ∑ i,a i*x i
def inside (A : HPoly n) (s : Step n) : HPoly n := ⟨rational s.normal,s.bound⟩::A
def outside (A : HPoly n) (s : Step n) : HPoly n := ⟨-(rational s.normal),-(s.bound+1:ℤ)⟩::A
private theorem dot_cast (a x : Point n) : dot (rational a) (rational x)=(height a x:ℚ) := by
  simp [dot,height,rational]
private theorem inside_spec (A : HPoly n) (s : Step n) (x : Point n) :
    inPoly (inside A s) (rational x) ↔ height s.normal x≤s.bound ∧ inPoly A (rational x) := by
  simp only [inside,inPoly,List.forall_mem_cons,dot_cast,Int.cast_le]
private theorem outside_spec (A : HPoly n) (s : Step n) (x : Point n) :
    inPoly (outside A s) (rational x) ↔ s.bound<height s.normal x ∧ inPoly A (rational x) := by
  simp only [outside,inPoly,List.forall_mem_cons,neg_dot,dot_cast,Int.cast_neg,neg_le_neg_iff,Int.cast_le]
  constructor <;> rintro ⟨h,k⟩ <;> exact ⟨by omega,k⟩

def nonnegative (q : Objective n) (D : HPoly n) :=
  match CubicEssentialMinimum.solve q D with
  | .empty => true
  | .unbounded => false
  | .minimum x => decide (0≤evaluate q x)
attribute [local irreducible] CubicEssentialMinimum.solve RankThreeMinimum.checkedSolve
theorem nonnegative_spec (q : Objective n) (D : HPoly n) (hq : IsQuadratic q) :
    nonnegative q D=true ↔ ∀ x,inPoly D (rational x) → 0≤evaluate q x := by
  have hc := CubicEssentialMinimum.solve_correct q D
    (CubicEssentialMinimum.charts_of_factors _ _ (CubicEssentialForms.quadratic_factors _ _ hq))
  unfold nonnegative
  cases e : CubicEssentialMinimum.solve q D with
  | empty => rw [e] at hc; exact ⟨fun _ x hx => (hc x hx).elim,fun _ => rfl⟩
  | unbounded =>
    rw [e] at hc; obtain ⟨x,hx,hl⟩ := hc 0
    exact ⟨fun h => by contradiction,fun h => ((not_le_of_gt hl) (h x hx)).elim⟩
  | minimum z =>
    rw [e] at hc; rw [decide_eq_true_eq]
    exact ⟨fun h x hx => h.trans (hc.2 _ hx),fun h => h z hc.1⟩
def slack (h : Inequality n) (v : Point n) :=
  linearPoly (-h.coeff) (h.rhs-dot h.coeff (rational v))
private theorem slack_low (h : Inequality n) (v : Point n) : IsQuadratic (slack h v) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · trivial
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht; trivial
private theorem slack_spec (h : Inequality n) (v x : Point n) :
    0≤evaluate (slack h v) x ↔ dot h.coeff (rational (x+v))≤h.rhs := by
  rw [slack,linear_eval,neg_dot]
  have add : dot h.coeff (rational (x+v))=dot h.coeff (rational x)+dot h.coeff (rational v) := by
    simp [dot,rational,mul_add,Finset.sum_add_distrib]
  rw [add]; constructor <;> intro he <;> linarith
def check (f : Objective n) (A : HPoly n) (s : Step n) : Bool :=
  decide (height s.normal s.direction<0) &&
    nonnegative (delta (scale (-1) f) s.direction) (outside A s) &&
    A.all (fun h => nonnegative (slack h s.direction) (outside A s))
def valid (f : Objective n) (A : HPoly n) (s : Step n) :=
  height s.normal s.direction<0 ∧ ∀ x,inPoly A (rational x) → s.bound<height s.normal x →
    inPoly A (rational (x+s.direction)) ∧ evaluate f (x+s.direction)≤evaluate f x
theorem check_iff (f : Objective n) (A : HPoly n) (s : Step n) : check f A s=true ↔ valid f A s := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    nonnegative_spec _ _ (delta_low (scale (-1) f) s.direction),nonnegative_spec _ _ (slack_low _ s.direction),outside_spec,slack_spec,delta_eval,eval_scale]
  constructor
  · rintro ⟨⟨hn,hf⟩,hp⟩
    refine ⟨hn,fun x hx hb => ⟨fun h hh => hp h hh x ⟨hb,hx⟩,?_⟩⟩
    have := hf x ⟨hb,hx⟩; linarith
  · rintro ⟨hn,h⟩
    refine ⟨⟨hn,fun x ⟨hb,hx⟩ => ?_⟩,fun row hr x ⟨hb,hx⟩ => (h x hx hb).1 row hr⟩
    have := (h x hx hb).2; linarith

theorem representative (f : Objective n) (A : HPoly n) (s : Step n) (h : valid f A s)
    (x : Point n) (hx : inPoly A (rational x)) :
    ∃ y,inPoly (inside A s) (rational y) ∧ evaluate f y≤evaluate f x := by
  by_cases hb : height s.normal x≤s.bound
  · exact ⟨x,(inside_spec ..).2 ⟨hb,hx⟩,le_rfl⟩
  · obtain ⟨hy,le⟩ := h.2 x hx (lt_of_not_ge hb)
    obtain ⟨y,hm,hl⟩ := representative f A s h (x+s.direction) hy
    exact ⟨y,hm,hl.trans le⟩
termination_by (height s.normal x-s.bound).toNat
decreasing_by
  have ha : height s.normal (x+s.direction)=height s.normal x+height s.normal s.direction := by
    simp [height,mul_add,Finset.sum_add_distrib]
  have := h.1; rw [ha]; omega

def run (f : Objective n) (A : HPoly n) : List (Step n) → Option (Answer (Point n))
  | [] => RankThreeMinimum.checkedSolve f A
  | s::ss => if check f A s then run f (inside A s) ss else none
theorem original (f : Objective n) (A : HPoly n) (ss : List (Step n)) (ans : Answer (Point n))
    (hr : run f A ss=some ans) : Correct (evaluate f) (fun x => inPoly A (rational x)) ans := by
  induction ss generalizing A with
  | nil => exact RankThreeMinimum.checkedSolve_sound f A hr
  | cons s ss ih =>
    simp only [run] at hr
    split at hr
    · rename_i hc
      exact BinaryQuadraticMinimum.dominated (ih (inside A s) hr)
        (fun x hx => ((inside_spec ..).1 hx).2) (representative f A s ((check_iff ..).1 hc))
    · contradiction
def finalDomain (A : HPoly n) : List (Step n) → HPoly n
  | [] => A
  | s::ss => finalDomain (inside A s) ss
def validSequence (f : Objective n) (A : HPoly n) : List (Step n) → Prop
  | [] => True
  | s::ss => valid f A s ∧ validSequence f (inside A s) ss
theorem complete (f : Objective n) (A : HPoly n) (ss : List (Step n)) (hv : validSequence f A ss)
    (hr : rank (finalDomain A ss)≤3) :
    run f A ss=some (RankThreeMinimum.solve f (finalDomain A ss)) := by
  induction ss generalizing A with
  | nil => exact RankThreeMinimum.checkedSolve_complete f A hr
  | cons s ss ih =>
    simp only [run,(check_iff ..).2 hv.1,if_true,finalDomain]
    exact ih _ hv.2 hr
private instance : Encodable (Step n) :=
  Encodable.ofEquiv (Point n × Point n × ℤ)
    ⟨fun s => (s.normal,s.direction,s.bound),fun x => ⟨x.1,x.2.1,x.2.2⟩,fun _ => rfl,fun _ => rfl⟩

def accepts (f : Objective n) (A : HPoly n) : List (Step n) → Bool
  | [] => (IntegerMonoidCover.cover A).all (fun c => decide (c.rays.length≤3))
  | s::ss => check f A s && accepts f (inside A s) ss
theorem accepts_iff (f : Objective n) (A : HPoly n) (ss : List (Step n)) :
    accepts f A ss=true ↔ validSequence f A ss ∧
      ∀ c∈IntegerMonoidCover.cover (finalDomain A ss),c.rays.length≤3 := by
  induction ss generalizing A with
  | nil => simp [accepts,validSequence,finalDomain]
  | cons s ss ih => simp only [accepts,Bool.and_eq_true,check_iff,ih,validSequence,finalDomain,and_assoc]

def reducibleInput (f : Objective n) (A : HPoly n) :=
  ∃ ss,validSequence f A ss ∧ rank (finalDomain A ss)≤3
theorem found (f : Objective n) (A : HPoly n) (h : reducibleInput f A) :
    ∃ ss,accepts f A ss=true := by
  obtain ⟨ss,hv,hr⟩ := h
  exact ⟨ss,(accepts_iff ..).2 ⟨hv,fun c hc => ((IntegerMonoidCover.cover_correct _).1 c hc).2.2.2.trans hr⟩⟩
def discover (f : Objective n) (A : HPoly n) (h : reducibleInput f A) : Answer (Point n) :=
  let ss := Encodable.choose (found f A h)
  RankThreeMinimum.solve f (finalDomain A ss)
private theorem lift_answer (f : Objective n) (A : HPoly n) (ss) (hv : validSequence f A ss)
    (ans : Answer (Point n)) (h : Correct (evaluate f) (fun x => inPoly (finalDomain A ss) (rational x)) ans) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) ans := by
  induction ss generalizing A with
  | nil => exact h
  | cons s ss ih =>
    exact BinaryQuadraticMinimum.dominated (ih _ hv.2 h) (fun x hx => ((inside_spec ..).1 hx).2)
      (representative f A s hv.1)
/-- A proposed sequence can be checked independently of the search that produced it. -/
theorem accepted_correct (f : Objective n) (A : HPoly n) (ss : List (Step n))
    (ok : accepts f A ss=true) : Correct (evaluate f) (fun x => inPoly A (rational x))
    (RankThreeMinimum.solve f (finalDomain A ss)) := by
  obtain ⟨hv,hc⟩ := (accepts_iff f A ss).1 ok
  apply lift_answer f A ss hv
  simpa only [RankThreeMinimum.solve,←(IntegerMonoidCover.cover_correct _).2] using
    RankThreeMinimum.collection_correct f _ hc

theorem discover_correct (f : Objective n) (A : HPoly n) (h : reducibleInput f A) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (discover f A h) := by
  let ss := Encodable.choose (found f A h)
  exact accepted_correct f A ss (Encodable.choose_spec (found f A h))
end CubicHalfspaceDescent

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicHalfspaceDescent.nonnegative_spec,
    `CubicHalfspaceDescent.check_iff,
    `CubicHalfspaceDescent.representative,
    `CubicHalfspaceDescent.original,
    `CubicHalfspaceDescent.complete,
    `CubicHalfspaceDescent.accepts_iff,
    `CubicHalfspaceDescent.found,
    `CubicHalfspaceDescent.accepted_correct,
    `CubicHalfspaceDescent.discover_correct]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
