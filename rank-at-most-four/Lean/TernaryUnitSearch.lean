import TernaryCubicOptimizer
import TernaryUnitDescent
import Mathlib.Combinatorics.Nullstellensatz

/-! Search for an integral affine norm symmetry and grid certificates on its
four complementary polyhedra. The field presentation and unit matrix can
occur entirely in the termination proof. -/
namespace TernaryUnitSearch
set_option maxHeartbeats 1600000
open CubicPolyhedra IntegerLineOptimizer TernaryLeading TernaryCoerciveCells
open TernaryUnitDescent TernarySlices IntegerMonoidCover CubicOrthantReduction

def chart (H : ℕ) : (k : ℕ) → Objective k → Bool
  | 3,f => (List.range (H+1)).any (gridCheck f)
  | k,_ => decide (k≤2)

theorem chart_mono {H J : ℕ} (h : H≤J) (k : ℕ) (f : Objective k) (hc : chart H k f=true) :
    chart J k f=true := by
  match k with
  | 0 | 1 | 2 | _+4 => exact hc
  | 3 =>
    obtain ⟨D,hm,hd⟩ := List.any_eq_true.mp hc
    exact List.any_eq_true.mpr ⟨D,List.mem_range.mpr (lt_of_lt_of_le (List.mem_range.mp hm) (by omega)),hd⟩

theorem chart_ready (H k : ℕ) (f : Objective k) (h : chart H k f=true) : Ready k f := by
  match k with
  | 0 | 1 | 2 => simp [Ready]
  | k+4 => simp [chart] at h
  | 3 =>
    obtain ⟨D,_,hd⟩ := List.any_eq_true.mp h
    have hD : 0<D := (of_decide_eq_true hd).1
    exact Or.inl (fun x hx => (one_div_pos.mpr (by exact_mod_cast hD)).trans_le (grid_margin f hd hx))

theorem chart_exists (f : Objective 3) (A : HPoly 3) (hp : onCone f A) (c : Cell 3) (hc : c∈cover A) :
    ∃ H,chart H c.rays.length (pullback c f)=true := by
  have hl := ((cover_correct A).1 c hc).2.2.2.trans (TernaryQuadratic.rank_three A)
  have hs (x) (hx : face x) : 0<form (pullback c f) x := by
    rw [leading_pullback]
    have hn : x≠0 := by rintro rfl; obtain ⟨i,hi⟩ := hx.2; simp at hi
    exact hp _ (OrthantRayTransfer.linear_recession A c hc (fun i => (hx.1 i).1))
      (OrthantRayTransfer.linear_ne_zero c ((cover_correct A).1 c hc).2.2.1 hn)
  suffices ∀ k,∀ g : Objective k,k≤3 → (∀ x,face x → 0<form g x) → ∃ H,chart H k g=true from
    this _ _ hl hs
  intro k g hk h
  match k with
  | 0 | 1 | 2 => exact ⟨0,rfl⟩
  | 3 =>
    obtain ⟨D,hd⟩ := grid_exists g h
    exact ⟨D,List.any_eq_true.mpr ⟨D,List.mem_range.mpr (Nat.lt_succ_self _),hd⟩⟩
  | k+4 => omega

theorem finite_bound {α : Type*} (cs : List α) (P : ℕ → α → Prop)
    (hm : ∀ H J,H≤J → ∀ c,P H c → P J c) (hs : ∀ c∈cs,∃ H,P H c) :
    ∃ H,∀ c∈cs,P H c := by
  induction cs with
  | nil => exact ⟨0,by simp⟩
  | cons c cs ih =>
    obtain ⟨D,hd⟩ := hs c List.mem_cons_self
    obtain ⟨M,hM⟩ := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    refine ⟨max D M,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl|ht
    · exact hm _ _ (le_max_left ..) _ hd
    · exact hm _ _ (le_max_right ..) _ (hM _ ht)

def checkDomain (f : Objective 3) (H : ℕ) (A : HPoly 3) : Bool :=
  (cover A).all fun c => chart H c.rays.length (pullback c f)

theorem check_mono (f : Objective 3) (A : HPoly 3) {H J : ℕ} (h : H≤J) (hc : checkDomain f H A=true) :
    checkDomain f J A=true := List.all_eq_true.mpr fun c hm => chart_mono h _ _ (List.all_eq_true.mp hc c hm)

theorem check_exists (f : Objective 3) (A : HPoly 3) (hp : onCone f A) : ∃ H,checkDomain f H A=true := by
  obtain ⟨H,h⟩ := finite_bound (cover A) (fun D c => chart D c.rays.length (pullback c f)=true)
    (fun _ _ hh c => chart_mono hh _ _) (chart_exists f A hp)
  exact ⟨H,List.all_eq_true.mpr h⟩

def onDomain (f : Objective 3) (H : ℕ) (A : HPoly 3) (h : checkDomain f H A=true) :=
  collection f (cover A) (fun c hm => chart_ready H _ _ (List.all_eq_true.mp h c hm))

theorem onDomain_correct (f : Objective 3) (H : ℕ) (A : HPoly 3) (h : checkDomain f H A=true) :
    Correct (evaluate f) (fun x => RationalProjection.inPoly A (rational x)) (onDomain f H A h) := by
  simpa only [onDomain,← (cover_correct A).2] using
    collection_correct f (cover A) (fun c hm => chart_ready H _ _ (List.all_eq_true.mp h c hm))

attribute [irreducible] onDomain

def pieces (f : Objective 3) (H : ℕ) : (As : List (HPoly 3)) →
    (∀ A∈As,checkDomain f H A=true) → Answer (Point 3)
  | [],_ => .empty
  | A::As,h => merge (evaluate f) (onDomain f H A (h _ List.mem_cons_self))
    (pieces f H As (fun t ht => h t (List.mem_cons_of_mem _ ht)))

theorem pieces_correct (f : Objective 3) (H : ℕ) (As : List (HPoly 3)) (h) :
    Correct (evaluate f) (Covered As) (pieces f H As h) := by
  induction As with
  | nil => simp [Covered,pieces,Correct]
  | cons A As ih =>
    convert merge_correct (onDomain_correct f H A (h _ List.mem_cons_self))
      (ih (fun t ht => h t (List.mem_cons_of_mem _ ht))) using 2
    simp [Covered,List.mem_cons,or_and_right,exists_or]

def affineCell (B : Rows) (s : Point 3) : Cell 3 :=
  ⟨s,[fun i => B i 0,fun i => B i 1,fun i => B i 2]⟩

theorem affine_param (B : Rows) (s : Point 3) (z : Fin 3 → ℕ) :
    param s (affineCell B s).rays z=image B s (intPoint z) := by
  funext i
  simp [affineCell,param,step,line,image,IntegerPolyhedronFeasibility.sumZ,intPoint,Fin.sum_univ_three,Fin.tail]
  ring

def invariant (f : Objective 3) (B : Rows) (s : Point 3) :=
  TernaryCubicOptimizer.same f (pullback (affineCell B s) f)

theorem invariant_sound (f : Objective 3) (B : Rows) (s : Point 3) (h : invariant f B s=true)
    (x : Point 3) (hx : nonneg x) : evaluate f (image B s x)≤evaluate f x := by
  let z : Fin 3 → ℕ := fun i => (x i).toNat
  have he : intPoint z=x := by funext i; exact Int.toNat_of_nonneg (hx i)
  have hv := TernaryCubicOptimizer.same_eval h (intPoint z)
  rw [pullback_eval,show (affineCell B s).anchor=s from rfl,affine_param,he] at hv
  exact hv.ge

/-- Equality on the nonnegative lattice implies equality of the actual sparse
polynomials. Four input values in each coordinate suffice. -/
theorem same_of_values (f g : Objective 3)
    (h : ∀ z : Fin 3 → ℕ,evaluate f (intPoint z)=evaluate g (intPoint z)) :
    TernaryCubicOptimizer.same f g=true := by
  let w := f++CubicDifferences.scale (-1) g
  change CubicDifferences.zeroTest w=true
  apply (CubicDifferences.zeroTest_iff w).2
  let S : Finset ℚ := {0,1,2,3}
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (asPolynomial w) (fun _ => S)
  · intro i
    have hS : S.card=4 := by decide
    rw [hS]
    exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree ..).trans (encoding_sound w))
  · intro x hx
    have hN (i) : ∃ k : ℕ,x i=(k:ℚ) := by
      have hr := hx i
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with h0|h1|h2|h3
      · exact ⟨0,h0⟩
      · exact ⟨1,h1⟩
      · exact ⟨2,h2⟩
      · exact ⟨3,h3⟩
    choose k hk using hN
    have he : x=fun i => ((intPoint k i:ℤ):ℚ) := by funext i; simpa [intPoint] using hk i
    rw [he,polynomial_semantics]
    change evaluate (f++CubicDifferences.scale (-1) g) (intPoint k)=0
    rw [eval_append,CubicDifferences.eval_scale,h k]; ring

theorem invariant_of_values (f : Objective 3) (B : Rows) (s : Point 3)
    (h : ∀ x : Point 3,evaluate f (image B s x)=evaluate f x) : invariant f B s=true := by
  apply same_of_values
  intro z
  rw [pullback_eval,show (affineCell B s).anchor=s from rfl,affine_param,h]

abbrev Trial := Rows × Point 3 × ℕ
def accepted (f : Objective 3) (g : Trial) := invariant f g.1 g.2.1 &&
  (shell g.1 g.2.1).all (checkDomain f g.2.2)
def hasSymmetry (f : Objective 3) := ∃ B s,invariant f B s=true ∧ contracts f B

theorem exists_trial (f : Objective 3) (hf : hasSymmetry f) : ∃ g,accepted f g=true := by
  obtain ⟨B,s,hi,hc⟩ := hf
  obtain ⟨H,hh⟩ := finite_bound (shell B s) (fun N A => checkDomain f N A=true)
    (fun _ _ hn A => check_mono f A hn)
    (fun A hm => check_exists f A (shell_positive f B s hc A hm))
  exact ⟨(B,s,H),Bool.and_eq_true_iff.mpr ⟨hi,List.all_eq_true.mpr hh⟩⟩

def result (f : Objective 3) (g : Trial) (h : accepted f g=true) :=
  pieces f g.2.2 (shell g.1 g.2.1) (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2)

theorem result_correct (f : Objective 3) (g : Trial) (h : accepted f g=true) :
    Correct (evaluate f) nonneg (result f g h) := by
  unfold result
  apply BinaryQuadraticMinimum.dominated (pieces_correct f g.2.2 (shell g.1 g.2.1) (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2))
    (fun x hx => ((shell_spec _ _ x).1 hx).1)
  exact descent f g.1 g.2.1 (invariant_sound f g.1 g.2.1 (Bool.and_eq_true_iff.mp h).1)

def solve (f : Objective 3) (hf : hasSymmetry f) : Answer (Point 3) :=
  result f _ (Encodable.choose_spec (exists_trial f hf))

theorem solve_correct (f : Objective 3) (hf : hasSymmetry f) :
    Correct (evaluate f) nonneg (solve f hf) := result_correct .. 

end TernaryUnitSearch
