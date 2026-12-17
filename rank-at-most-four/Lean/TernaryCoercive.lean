import TernaryLeading

/-! A uniform exact optimizer whenever the normalized ternary leading form
is strictly positive, or has a negative value. Termination on this union
follows from compactness and the rational grid theorem. -/
namespace TernaryCoercive
open CubicPolyhedra IntegerLineOptimizer TernarySlices TernaryLeading

def costTerm {n : ℕ} (c : ℚ) : Monomial n → ℚ
  | .linear _ | .quadratic .. => |c|
  | _ => 0
def cost {n : ℕ} (f : Objective n) : ℚ := (f.map fun t => costTerm t.1 t.2).sum

theorem lower_terms {n : ℕ} (f : Objective n) {x : Point n} {R : ℚ}
    (hr : 1 ≤ R) (hx : ∀ i, 0 ≤ (x i:ℚ) ∧ (x i:ℚ) ≤ R) :
    evaluate f 0 + lead f x - cost f * R^2 ≤ evaluate f x := by
  have hr0 : 0 ≤ R := by linarith
  have hr2 : R ≤ R^2 := by nlinarith only [mul_nonneg hr0 (sub_nonneg.mpr hr)]
  induction f with
  | nil => simp [evaluate,lead,onLine,cost]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change c*m.eval 0+evaluate ts 0+(c*(m.onLine 0 x).a+lead ts x)-
      (costTerm c m+cost ts)*R^2 ≤ c*m.eval x+evaluate ts x
    have hm : c*m.eval 0+c*(m.onLine 0 x).a-costTerm c m*R^2 ≤ c*m.eval x := by
      cases m with
      | constant => simp [Monomial.eval,Monomial.onLine,costTerm]
      | cubic i j k => simp [Monomial.eval,Monomial.onLine,costTerm]
      | linear i =>
        simpa [Monomial.eval,Monomial.onLine,costTerm] using
          BinaryCoerciveMinimum.abs_term c (x i) (R^2) (hx i).1 ((hx i).2.trans hr2)
      | quadratic i j =>
        have hu := mul_le_mul (hx i).2 (hx j).2 (hx j).1 hr0
        simpa [Monomial.eval,Monomial.onLine,costTerm] using
          BinaryCoerciveMinimum.abs_term c ((x i:ℚ)*x j) (R^2) (mul_nonneg (hx i).1 (hx j).1) (by simpa [sq] using hu)
    linarith only [ih,hm]

def top (x : Point 3) : ℤ := max (x 0) (max (x 1) (x 2))

theorem top_spec (x : Point 3) : (∀ i,x i ≤ top x) ∧ ∃ i,x i=top x := by
  constructor
  · intro i; fin_cases i <;> simp [top]
  · unfold top
    rcases le_total (x 1) (x 2) with h|h <;> simp only [max_eq_right h,max_eq_left h]
    all_goals first
      | exact (le_total (x 0) (x 2)).elim (fun h => ⟨2,(max_eq_right h).symm⟩) (fun h => ⟨0,(max_eq_left h).symm⟩)
      | exact (le_total (x 0) (x 1)).elim (fun h => ⟨1,(max_eq_right h).symm⟩) (fun h => ⟨0,(max_eq_left h).symm⟩)

theorem lead_margin (f : Objective 3) {D : ℕ} (h : gridCheck f D=true)
    {x : Point 3} (hx : nonneg x) (ht : 0<top x) :
    (top x:ℚ)^3 ≤ D*lead f x := by
  let R : ℝ := top x
  have hr : 0<R := by dsimp [R]; exact_mod_cast ht
  let y : Fin 3 → ℝ := fun i => (x i:ℝ)/R
  have hy : face y := by
    obtain ⟨hh,i,hi⟩ := top_spec x
    exact ⟨fun j => ⟨div_nonneg (by exact_mod_cast hx j) hr.le,(div_le_one hr).2 (by dsimp [R]; exact_mod_cast hh j)⟩,
      i,by simp [y,hi,R,ne_of_gt hr]⟩
  have he : (lead f x:ℝ)=R^3*form f y := by
    rw [lead_eq,← form_scale]; congr 1; funext i
    change _ = R*((x i:ℝ)/R); field_simp [ne_of_gt hr]
  have hd : (0:ℝ)<D := by exact_mod_cast (of_decide_eq_true h).1
  have hs := (div_le_iff₀ hd).1 (grid_margin f h hy)
  have hh := mul_le_mul_of_nonneg_left hs (pow_nonneg hr.le 3)
  have hi : (top x:ℝ)^3 ≤ D*(lead f x:ℝ) := by rw [he]; nlinarith only [hh]
  exact_mod_cast hi

def cutoff (f : Objective 3) (D : ℕ) : ℕ := ⌈(D:ℚ)*cost f⌉₊

theorem outside (f : Objective 3) {D : ℕ} (h : gridCheck f D=true) {x : Point 3}
    (hx : nonneg x) (ht : (cutoff f D:ℤ)<top x) : evaluate f 0 ≤ evaluate f x := by
  have hp : 0<top x := (Int.natCast_nonneg _).trans_lt ht
  have h1 : (1:ℚ) ≤ top x := by exact_mod_cast (show 1 ≤ top x by omega)
  have hb := lower_terms f h1 (x:=x) (fun i => ⟨by exact_mod_cast hx i,by exact_mod_cast (top_spec x).1 i⟩)
  have hc : (D:ℚ)*cost f ≤ top x :=
    (Nat.le_ceil _).trans (by exact_mod_cast ht.le)
  have hd : (0:ℚ)<D := by exact_mod_cast (of_decide_eq_true h).1
  have hg := lead_margin f h hx hp
  have hs : cost f * (top x:ℚ)^2 ≤ lead f x := by
    apply le_of_mul_le_mul_left (a:=(D:ℚ)) _ hd
    nlinarith only [hg,mul_le_mul_of_nonneg_right hc (sq_nonneg (top x:ℚ))]
  linarith only [hb,hs]

def inBox (N : ℕ) (x : Point 3) := nonneg x ∧ ∀ i,x i ≤ (N:ℤ)
def insertBest {X : Type*} (F : X → ℚ) (s t : X) := if F t<F s then t else s
def scan {X : Type*} (F : X → ℚ) (xs : List X) (s : X) := xs.foldl (insertBest F) s

theorem scan_spec {X : Type*} (F : X → ℚ) (xs : List X) (s : X) :
    (scan F xs s=s ∨ scan F xs s∈xs) ∧ F (scan F xs s) ≤ F s ∧ ∀ x∈xs,F (scan F xs s) ≤ F x := by
  induction xs generalizing s with
  | nil => simp [scan]
  | cons t ts ih =>
    simp only [scan,List.foldl_cons] at ⊢
    change (scan F ts (insertBest F s t)=s ∨ scan F ts (insertBest F s t)∈t::ts) ∧ F (scan F ts (insertBest F s t)) ≤ F s ∧ ∀ x∈t::ts,F (scan F ts (insertBest F s t)) ≤ F x
    have hh := ih (insertBest F s t)
    have hst : (insertBest F s t=s ∨ insertBest F s t=t) ∧ F (insertBest F s t) ≤ F s ∧ F (insertBest F s t) ≤ F t := by
      unfold insertBest; split <;> rename_i h
      · exact ⟨Or.inr rfl,h.le,le_rfl⟩
      · exact ⟨Or.inl rfl,le_rfl,le_of_not_gt h⟩
    refine ⟨?_,hh.2.1.trans hst.2.1,?_⟩
    · rcases hh.1 with he|hm
      · rw [he]; rcases hst.1 with h|h <;> simp [h]
      · exact Or.inr (List.mem_cons_of_mem _ hm)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hm
      · exact hh.2.1.trans hst.2.2
      · exact hh.2.2 x hm

def points (N : ℕ) : List (Point 3) :=
  (boxPoints 3 N).filter fun x => decide (∀ i,0 ≤ x i)

theorem points_spec (N : ℕ) (x : Point 3) : x∈points N ↔ inBox N x := by
  simp only [points,List.mem_filter,boxPoints_spec,decide_eq_true_eq,inBox,nonneg]
  constructor
  · rintro ⟨h,hl⟩; exact ⟨hl,fun i => (le_abs_self _).trans (h i)⟩
  · rintro ⟨hl,hu⟩; exact ⟨fun i => by rw [abs_of_nonneg (hl i)]; exact hu i,hl⟩

def boxMinimum (f : Objective 3) (N : ℕ) := scan (evaluate f) (points N) 0

theorem box_spec (f : Objective 3) (N : ℕ) :
    inBox N (boxMinimum f N) ∧ ∀ x,inBox N x → evaluate f (boxMinimum f N) ≤ evaluate f x := by
  have h := scan_spec (evaluate f) (points N) 0
  refine ⟨?_,fun x hx => h.2.2 x ((points_spec ..).2 hx)⟩
  rcases h.1 with he|hm
  · rw [boxMinimum,he]; exact ⟨fun _ => le_rfl,fun _ => Int.natCast_nonneg _⟩
  · exact (points_spec ..).1 hm

def positiveSolve (f : Objective 3) (D : ℕ) : Answer (Point 3) := .minimum (boxMinimum f (cutoff f D))

theorem positive_correct (f : Objective 3) {D : ℕ} (h : gridCheck f D=true) :
    Correct (evaluate f) nonneg (positiveSolve f D) := by
  have hb := box_spec f (cutoff f D)
  refine ⟨hb.1.1,fun x hx => ?_⟩
  by_cases ht : (cutoff f D:ℤ)<top x
  · exact (hb.2 0 ⟨fun _ => le_rfl,fun _ => Int.natCast_nonneg _⟩).trans (outside f h hx ht)
  · exact hb.2 x ⟨hx,fun i => ((top_spec x).1 i).trans (le_of_not_gt ht)⟩

def negativeGrid (f : Objective 3) (D : ℕ) := decide (∃ u : Grid D, lead f (raw u)<0)

theorem negative_correct (f : Objective 3) {D : ℕ} (h : negativeGrid f D=true) :
    Correct (evaluate f) nonneg .unbounded := by
  obtain ⟨u,hu⟩ := of_decide_eq_true h
  let v := raw u
  intro B
  obtain ⟨k,hk⟩ := BinaryCoerciveMinimum.descending (onLine f 0 v) (BinaryCoerciveMinimum.clear_negative _ hu) B
  exact ⟨_,TernaryLineDescent.ray_nonneg (y:=0) (fun _ => le_rfl) (v:=v) (fun _ => Int.natCast_nonneg _) k,(restrict_eval ..) ▸ hk⟩

theorem negative_exists (f : Objective 3) {x : Fin 3 → ℝ} (hx : face x) (hn : form f x<0) :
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

def Regular (f : Objective 3) := Strict f ∨ ∃ x : Fin 3 → ℝ,face x ∧ form f x<0
def passes (f : Objective 3) (D : ℕ) := negativeGrid f D || gridCheck f D

theorem terminates (f : Objective 3) (h : Regular f) : ∃ D,passes f D=true := by
  rcases h with h|⟨x,hx,hn⟩
  · obtain ⟨D,hd⟩ := grid_exists f h; exact ⟨D,by simp [passes,hd]⟩
  · obtain ⟨D,hd⟩ := negative_exists f hx hn; exact ⟨D,by simp [passes,hd]⟩

def run (f : Objective 3) (D : ℕ) : Option (Answer (Point 3)) :=
  if negativeGrid f D then some .unbounded else if gridCheck f D then some (positiveSolve f D) else none

theorem run_sound (f : Objective 3) (D : ℕ) {a} (h : run f D=some a) :
    Correct (evaluate f) nonneg a := by
  unfold run at h
  split at h
  · cases h; exact negative_correct f ‹_›
  · split at h
    · cases h; exact positive_correct f ‹_›
    · cases h

def solve (f : Objective 3) (h : Regular f) : Answer (Point 3) :=
  let D := Nat.find (terminates f h)
  if negativeGrid f D then .unbounded else positiveSolve f D

theorem solve_correct (f : Objective 3) (h : Regular f) : Correct (evaluate f) nonneg (solve f h) := by
  unfold solve
  dsimp only
  split <;> rename_i hn
  · exact negative_correct f hn
  · have ht := Nat.find_spec (terminates f h)
    change (_ || _) = true at ht
    rw [Bool.or_eq_true] at ht
    exact positive_correct f (ht.resolve_left hn)

end TernaryCoercive
