import CubicPositiveDescent
namespace CubicWeightedSquares
open CubicPolyhedra CubicPositiveLeading CubicPositiveMinimum IntegerMonoidCover CubicOrthantReduction
open IntegerLineOptimizer RationalProjection OneRecessionDirection TernarySlices QuadraticPullback
variable {n : ℕ}
abbrev Form (n : ℕ) := Fin n → ℚ
abbrev Block (n : ℕ) := Form n × Form n
def value (L : Form n) (x : Point n) := dot L (rational x)
def cost (q : Objective n) (bs : List (Block n)) (x : Point n) : ℚ :=
  evaluate q x + (bs.map fun b => value b.1 x * (value b.2 x)^2).sum
def parts (c : Cell n) (L : Form n) : List (Factor c.rays.length) :=
  (value L c.anchor,none)::(List.finRange c.rays.length).map fun j => (value L (c.rays.get j),some j)
def model (c : Cell n) (q : Objective n) (bs : List (Block n)) : Objective c.rays.length :=
  pullback c q ++ bs.flatMap fun b => expand3 1 (parts c b.1) (parts c b.2) (parts c b.2)

theorem parts_value (c : Cell n) (L : Form n) (z : Fin c.rays.length → ℕ) :
    ((parts c L).map (fun t => t.1*factorValue (intPoint z) t.2)).sum=value L (param c.anchor c.rays z) := by
  simp only [parts,List.map_cons,List.sum_cons,List.map_map,Function.comp_apply,factorValue,mul_one]
  simp only [←List.ofFn_eq_map, List.sum_ofFn]
  simp only [value,dot,rational,param_sum,Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_natCast,intPoint,
    Finset.mul_sum,Finset.sum_mul,mul_add,Finset.sum_add_distrib]
  congr 1; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  change (∑ j,L j*(c.rays.get i j:ℚ))*(z i:ℚ)=_
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring

theorem evaluation (c : Cell n) (q : Objective n) (bs : List (Block n)) (z : Fin c.rays.length → ℕ) :
    evaluate (model c q bs) (intPoint z)=cost q bs (param c.anchor c.rays z) := by
  rw [model,eval_append,pullback_eval,cost]; congr 1
  induction bs with
  | nil => simp [evaluate]
  | cons b bs ih =>
    simp only [List.flatMap_cons,eval_append,List.map_cons,List.sum_cons,ih,expand3_eval,parts_value,one_mul]; ring

def raysOK (c : Cell n) (b : Block n) :=
  (∀ j,0≤value b.1 (c.rays.get j)) ∧ ((∀ j,0≤value b.2 (c.rays.get j)) ∨ ∀ j,value b.2 (c.rays.get j)≤0)

private theorem component (c : Cell n) (L : Form n) (p : ℚ) (i : Fin c.rays.length)
    (h : (p,some i)∈parts c L) : p=value L (c.rays.get i) := by
  simp only [parts,List.mem_cons,List.mem_map] at h
  rcases h with h|⟨j,_,hj⟩
  · cases h
  · cases hj; rfl

theorem positive_model (c : Cell n) (q : Objective n) (hq : IsQuadratic q) (bs : List (Block n))
    (hb : ∀ b∈bs,raysOK c b) : Positive (model c q bs) := by
  apply List.all_eq_true.mpr
  intro e he
  rcases List.mem_append.mp he with h|h
  · have hh := pullback_quadratic c q hq e h
    obtain ⟨a,m⟩ := e; cases m <;> simp_all [ok,Low]
  · obtain ⟨b,hm,he⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨p,i⟩,hp,hi⟩ := List.mem_flatMap.mp he
    obtain ⟨⟨r,j⟩,hr,hj⟩ := List.mem_flatMap.mp hi
    obtain ⟨⟨s,k⟩,hs,rfl⟩ := List.mem_map.mp hj
    cases i <;> cases j <;> cases k <;> simp [ok,term]
    rw [component c b.1 p _ hp,component c b.2 r _ hr,component c b.2 s _ hs]
    obtain ⟨hn,hpos|hneg⟩ := hb b hm
    · exact mul_nonneg (mul_nonneg (hn _) (hpos _)) (hpos _)
    · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hn _) (hneg _)) (hneg _)

def cells (q : Objective n) (bs : List (Block n)) : List (Cell n) → Answer (Point n)
  | [] => .empty
  | c::cs => merge (cost q bs) (transport (param c.anchor c.rays)
      (level c.rays.length c.rays.length (model c q bs))) (cells q bs cs)
theorem cells_correct (q : Objective n) (bs : List (Block n)) (hq : IsQuadratic q) (cs : List (Cell n))
    (hb : ∀ c∈cs,∀ b∈bs,raysOK c b) : Correct (cost q bs) (fun x => ∃ c∈cs,c.contains x) (cells q bs cs) := by
  induction cs with
  | nil => simp [cells,Correct]
  | cons c cs ih =>
    have h := CubicPositiveMinimum.local_correct c.rays.length c.rays.length (model c q bs) (by omega)
      (Or.inr (Or.inl (positive_model c q hq bs (hb c List.mem_cons_self))))
    have hc : Correct (cost q bs) (fun x => c.contains x) (transport (param c.anchor c.rays)
        (level c.rays.length c.rays.length (model c q bs))) := by
      apply transport_correct (D:=fun _ => True)
      · simpa only [LocalCorrect,evaluation] using h
      · intro x; simp [Cell.contains]
    convert merge_correct hc (ih (fun d hd => hb d (List.mem_cons_of_mem _ hd))) using 2
    simp [List.mem_cons,or_and_right,exists_or]

def wall (L : Form n) (A : HPoly n) : HPoly n := ⟨L,0⟩::A
def pieces (A : HPoly n) : List (Form n) → List (HPoly n)
  | [] => [A]
  | L::ls => pieces (wall L A) ls ++ pieces (wall (-L) A) ls

theorem split_cover (A : HPoly n) (ls : List (Form n)) (x : Point n) :
    (∃ B∈pieces A ls,inPoly B (rational x)) ↔ inPoly A (rational x) := by
  induction ls generalizing A with
  | nil => simp [pieces]
  | cons L ls ih =>
    simp only [pieces,List.mem_append,or_and_right,exists_or,ih]
    have neg : dot (-L) (rational x)= -dot L (rational x) := by simp [dot,Finset.sum_neg_distrib]
    simp only [wall,inPoly,List.forall_mem_cons,neg]
    constructor
    · exact fun h => h.elim And.right And.right
    · intro h; rcases le_total (dot L (rational x)) 0 with hl|hl
      · exact Or.inl ⟨hl,h⟩
      · exact Or.inr ⟨by linarith,h⟩

def agrees (ls : List (Form n)) (B : HPoly n) :=
  ∀ L∈ls,(⟨L,0⟩ : Inequality n)∈B ∨ (⟨-L,0⟩ : Inequality n)∈B
theorem rows (A : HPoly n) (ls : List (Form n)) (B) (hm : B∈pieces A ls) :
    (∀ r∈A,r∈B) ∧ agrees ls B := by
  induction ls generalizing A with
  | nil => simp only [pieces,List.mem_singleton] at hm; subst B; simp [agrees]
  | cons L ls ih =>
    rcases List.mem_append.mp hm with hl|hr
    · obtain ⟨h,g⟩ := ih _ hl
      exact ⟨fun r hr => h r (List.mem_cons_of_mem _ hr),fun M hm => (List.mem_cons.mp hm).elim
        (fun eq => eq ▸ Or.inl (h _ List.mem_cons_self)) (g M)⟩
    · obtain ⟨h,g⟩ := ih _ hr
      exact ⟨fun r hr => h r (List.mem_cons_of_mem _ hr),fun M hm => (List.mem_cons.mp hm).elim
        (fun eq => eq ▸ Or.inr (h _ List.mem_cons_self)) (g M)⟩

def recessionWeights (A : HPoly n) (bs : List (Block n)) := ∀ b∈bs,∀ v : Point n,
    realVec v∈realRecession A → 0≤value b.1 v
def charts (A : HPoly n) (bs : List (Block n)) : List (Cell n) := (pieces A (bs.map Prod.snd)).flatMap cover
theorem signed_charts (A : HPoly n) (bs : List (Block n)) (hw : recessionWeights A bs) :
    ∀ c∈charts A bs,∀ b∈bs,raysOK c b := by
  intro c hc b hb
  obtain ⟨B,hm,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨contains,signs⟩ := rows A _ B hm
  have dir (j : Fin c.rays.length) := ((cover_correct B).1 c hc).2.1 _ (List.get_mem _ j)
  have row (L : Form n) (hr : (⟨L,0⟩ : Inequality n)∈B) (j : Fin c.rays.length) : value L (c.rays.get j)≤0 := by
    have h := dir j _ hr
    change (∑ i,(L i:ℝ)*((c.rays.get j i:ℤ):ℝ))≤0 at h
    unfold value dot rational; exact_mod_cast h
  refine ⟨fun j => hw _ hb _ (fun r hr => dir j r (contains _ hr)),?_⟩
  rcases signs b.2 (List.mem_map.mpr ⟨b,hb,rfl⟩) with h|h
  · exact Or.inr (row _ h)
  · left; intro j; have hh := row _ h j; simpa [value,dot,Finset.sum_neg_distrib] using hh

def solve (q : Objective n) (bs : List (Block n)) (A : HPoly n) := cells q bs (charts A bs)

theorem solve_correct (q : Objective n) (bs : List (Block n)) (A : HPoly n)
    (hq : IsQuadratic q) (hw : recessionWeights A bs) :
    Correct (cost q bs) (fun x => inPoly A (rational x)) (solve q bs A) := by
  have h := cells_correct q bs hq (charts A bs) (signed_charts A bs hw)
  have domain (x : Point n) : (∃ c∈charts A bs,c.contains x) ↔ inPoly A (rational x) := by
    rw [←split_cover A (bs.map Prod.snd) x]
    constructor
    · rintro ⟨c,hc,hx⟩; obtain ⟨B,hB,h⟩ := List.mem_flatMap.mp hc
      exact ⟨B,hB,((cover_correct B).2 x).mpr ⟨c,h,hx⟩⟩
    · rintro ⟨B,hB,hx⟩; obtain ⟨c,h,hx⟩ := ((cover_correct B).2 x).mp hx
      exact ⟨c,List.mem_flatMap.mpr ⟨B,hB,h⟩,hx⟩
  simpa only [domain] using h
end CubicWeightedSquares
namespace CubicSquareInput
open CubicWeightedSquares CubicPolyhedra QuadraticPullback CubicOrthantReduction IntegerMonoidCover CubicDifferences
open TernarySlices IntegerLineOptimizer RationalProjection
variable {n : ℕ}
def terms (L : Form n) : List (Factor n) := (List.finRange n).map fun i => (L i,some i)
def expanded (q : Objective n) (bs : List (Block n)) :=
  q++bs.flatMap fun b => expand3 1 (terms b.1) (terms b.2) (terms b.2)
theorem terms_value (L : Form n) (x : Point n) :
    ((terms L).map (fun t => t.1*factorValue x t.2)).sum=value L x := by
  simp [terms,value,dot,rational,List.map_map,Function.comp_def,←List.ofFn_eq_map,List.sum_ofFn,factorValue]
theorem expanded_value (q : Objective n) (bs : List (Block n)) (x : Point n) :
    evaluate (expanded q bs) x=cost q bs x := by
  rw [expanded,eval_append,cost]; congr 1
  induction bs with
  | nil => simp [evaluate]
  | cons b bs ih =>
    simp only [List.flatMap_cons,eval_append,List.map_cons,List.sum_cons,ih,expand3_eval,terms_value,one_mul]; ring
def residual (f : Objective n) (bs : List (Block n)) := f++scale (-1) (expanded (quadraticPart f) bs)
def coherent (c : Cell n) (b : Block n) : Bool :=
  decide ((∀ j,0≤value b.1 (c.rays.get j)) ∧ ((∀ j,0≤value b.2 (c.rays.get j)) ∨ ∀ j,value b.2 (c.rays.get j)≤0))
def check (f : Objective n) (A : HPoly n) (bs : List (Block n)) :=
  zeroTest (residual f bs) && (charts A bs).all (fun c => bs.all (coherent c))
theorem check_iff (f : Objective n) (A : HPoly n) (bs : List (Block n)) :
    check f A bs=true ↔ asPolynomial (residual f bs)=0 ∧ ∀ c∈charts A bs,∀ b∈bs,raysOK c b := by
  simp [check,zeroTest_iff,List.all_eq_true,coherent,raysOK]
def represented (f : Objective n) (A : HPoly n) := ∃ bs : List (Block n),
  asPolynomial (residual f bs)=0 ∧ recessionWeights A bs
theorem recognized (f : Objective n) (A : HPoly n) (h : represented f A) : ∃ bs,check f A bs=true := by
  obtain ⟨bs,he,hw⟩ := h
  exact ⟨bs,(check_iff ..).mpr ⟨he,signed_charts A bs hw⟩⟩
def solve (f : Objective n) (A : HPoly n) (h : represented f A) :=
  CubicWeightedSquares.solve (quadraticPart f) (Encodable.choose (recognized f A h)) A
theorem solve_correct (f : Objective n) (A : HPoly n) (h : represented f A) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve f A h) := by
  let bs := Encodable.choose (recognized f A h)
  have hh : check f A bs=true := Encodable.choose_spec (recognized f A h)
  have ⟨he,hw⟩ := (check_iff ..).mp hh
  have eq : evaluate f=cost (quadraticPart f) bs := by
    ext x
    have e := zero_eval ((zeroTest_iff _).mpr he) x
    rw [residual,eval_append,eval_scale,expanded_value] at e; linarith
  have sol := cells_correct _ bs (quadraticPart_low f) _ hw
  have domain (x : Point n) : (∃ c∈charts A bs,c.contains x) ↔ inPoly A (rational x) := by
    rw [←split_cover A (bs.map Prod.snd) x]; simp only [charts,List.mem_flatMap]
    constructor
    · rintro ⟨c,⟨B,hm,hc⟩,hx⟩; exact ⟨B,hm,((cover_correct B).2 x).mpr ⟨c,hc,hx⟩⟩
    · rintro ⟨B,hm,hx⟩; obtain ⟨c,hc,hx⟩ := ((cover_correct B).2 x).mp hx; exact ⟨c,⟨B,hm,hc⟩,hx⟩
  rw [eq]; simpa only [domain] using sol
end CubicSquareInput
namespace CubicRecursiveCones
open CubicPolyhedra CubicOrthantReduction CubicDifferences IntegerLineOptimizer OneRecessionDirection RationalProjection
open TernaryLeading CubicSecondOrder TernarySlices TernaryLineDescent CubicCriticalTail
open CubicFiberReduction CubicRegularEnds CubicFaceDescent IntegerMonoidCover CubicPolyhedralSingularCone
variable {n : ℕ}
def On (run : Lower n) (f : Objective n) (v : Point n) := ∀ A,A∈faces v →
    Correct (evaluate f) (fun x => inPoly A (rational x)) (run f A)
private theorem linear_at (run : Lower n) (f : Objective n) {v : Point n} (hf : On run f v) (hg₀ : On run (delta f v) v) (hv : v≠0) (hn : nonneg v)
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
  have hg := negative_spec g _ _ (union run g (faces v) hg₀)
  change Correct _ _ (if negative g (onUnion run g (faces v)) then _ else _)
  split <;> rename_i h
  · obtain ⟨y,hy,hs⟩ := hg.mp h
    intro B
    obtain ⟨k,hk⟩ := exists_nat_gt ((evaluate f y-B)/(-evaluate g y))
    have ht := (div_lt_iff₀ (neg_pos.mpr hs)).mp hk
    exact ⟨_,ray_nonneg ((faces_spec ..).1 hy).1 hn k,by rw [rayf]; linarith⟩
  · apply BinaryQuadraticMinimum.dominated (union run f _ hf)
      (fun y hy => ((faces_spec ..).1 hy).1)
    intro x hx
    obtain ⟨y,hy,m,rfl⟩ := split hv hn hx
    have hpos : 0≤evaluate g y := le_of_not_gt (fun hbad => h (hg.mpr ⟨y,hy,hbad⟩))
    exact ⟨y,hy,by rw [rayf]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hpos)⟩

theorem fiber_at (low : Lower (n+1)) (f : Objective (n+1)) {v : Point (n+1)} (hf : On low f v) (hg : On low (delta f v) v) (hc : copositive f) (hv : critical f v) :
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
  · apply linear_at low f hf hg hne hn
    intro x; have ht := hdiff x; rw [delta_eval] at ht; linarith

theorem tail_at (low : Lower (n+1)) (f : Objective (n+1)) (hc : copositive f) (B : ℕ) (hf : On low f (strip B)) (p : ℕ × ℕ)
    (h : admissible (shift f B) p) : Correct (evaluate f) nonneg (tailAnswer low f B p) := by
  convert merge_correct (union low f _ hf) (deep_correct f hc B p h) using 2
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

def Family : (b k : ℕ) → Objective k → Prop
  | 0,k,_ => k≤3
  | _+1,0,_ => True
  | b+1,k+1,f => k+1≤3 ∨ (copositive f ∧ rationalCones f ∧
    ∀ v A,A∈faces v → ∀ c∈cover A,Family b c.rays.length (pullback c f))

abbrev LocalFamily (b : ℕ) := (k : ℕ) → (f : Objective k) → Family b k f → Answer (Fin k → ℕ)
def collect {b : ℕ} (L : LocalFamily b) (f : Objective n) : (cs : List (Cell n)) →
    (∀ c∈cs,Family b c.rays.length (pullback c f)) → Answer (Point n)
  | [],_ => .empty
  | c::cs,h => merge (evaluate f) (transport (param c.anchor c.rays) (L _ _ (h c List.mem_cons_self)))
      (collect L f cs (fun d hd => h d (List.mem_cons_of_mem _ hd)))
def localOK {b : ℕ} (L : LocalFamily b) := ∀ k f (h : Family b k f),
  Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (L k f h)
theorem collect_correct {b : ℕ} (L : LocalFamily b) (hl : localOK L) (f : Objective n) (cs : List (Cell n)) (h) :
    Correct (evaluate f) (fun x => ∃ c∈cs,c.contains x) (collect L f cs h) := by
  induction cs with
  | nil => simp [collect,Correct]
  | cons c cs ih =>
    have hc : Correct (evaluate f) (fun x => c.contains x) (transport (param c.anchor c.rays) (L _ _ (h c List.mem_cons_self))) := by
      apply transport_correct (D:=fun _ => True)
      · simpa only [pullback_eval] using hl _ _ (h c List.mem_cons_self)
      · intro x; simp [Cell.contains]
    convert merge_correct hc (ih _) using 2
    simp [List.mem_cons,or_and_right,exists_or]

private instance : DecidableEq (Inequality n) := fun x y =>
  decidable_of_iff (x.coeff=y.coeff ∧ x.rhs=y.rhs) (by cases x; cases y; simp)
def shortLower {b : ℕ} (L : LocalFamily b) (f : Objective n) (v : Point n)
    (ready : ∀ A,A∈faces v → ∀ c∈cover A,Family b c.rays.length (pullback c f)) : Lower n := fun g A =>
  if he : g=f then if ha : A∈faces v then collect L f (cover A) (ready A ha) else .empty
  else CubicEssentialMinimum.solve g A

theorem lower_correct {b : ℕ} (L : LocalFamily b) (hl : localOK L) (f : Objective n) (v : Point n) (ready) :
    On (shortLower L f v ready) f v ∧ On (shortLower L f v ready) (delta f v) v := by
  have hf : On (shortLower L f v ready) f v := by
    intro A ha; simp only [shortLower,if_pos rfl,dif_pos ha]
    simpa only [(cover_correct A).2] using collect_correct L hl f (cover A) (ready A ha)
  refine ⟨hf,?_⟩; by_cases he : delta f v=f
  · rwa [he]
  · intro A ha; simp only [shortLower,dif_neg he]
    exact CubicEssentialMinimum.solve_correct _ _ (CubicEssentialMinimum.charts_of_factors _ _
      (CubicEssentialForms.quadratic_factors _ _ (delta_low f v)))

def heightStep {b k : ℕ} (L : LocalFamily b) (f : Objective (k+1))
    (cop : copositive f) (rw : rationalCones f)
    (next : ∀ v A,A∈faces v → ∀ c∈cover A,Family b c.rays.length (pullback c f)) : Answer (Point (k+1)) :=
  match Encodable.choose (exists_certificate f cop (witness f rw)) with
  | .inl (B,p) => tailAnswer (shortLower L f (strip B) (next _)) f B p
  | .inr v => fiberAnswer (shortLower L f v (next _)) f v

theorem step_correct {b k : ℕ} (L : LocalFamily b) (hl : localOK L) (f : Objective (k+1)) (cop rw next) :
    Correct (evaluate f) nonneg (heightStep L f cop rw next) := by
  let z := Encodable.choose (exists_certificate f cop (witness f rw))
  have hz : CubicCriticalTail.passes f z := Encodable.choose_spec (exists_certificate f cop (witness f rw))
  unfold heightStep
  change Correct _ _ (match z with | .inl (B,p) => tailAnswer (shortLower L f (strip B) (next _)) f B p | .inr v => fiberAnswer (shortLower L f v (next _)) f v)
  cases he : z with
  | inl p => rw [he] at hz; exact tail_at _ f cop _ (lower_correct L hl f _ (next _)).1 _ hz
  | inr v => rw [he] at hz; exact fiber_at _ f (lower_correct L hl f _ (next _)).1 (lower_correct L hl f _ (next _)).2 cop hz

def tower : (b : ℕ) → LocalFamily b
  | 0 => fun k f _ => RankThreeMinimum.localSolve k f
  | b+1 => fun k => match k with
    | 0 => fun f _ => RankThreeMinimum.localSolve 0 f
    | k+1 => fun f h => if hs : k+1≤3 then RankThreeMinimum.localSolve _ f else
      let p := h.resolve_left hs
      transport TernaryQuadratic.toNatPoint (heightStep (tower b) f p.1 p.2.1 p.2.2)
theorem tower_correct (b : ℕ) : localOK (tower b) := by
  induction b with
  | zero => intro k f h; exact RankThreeMinimum.local_correct _ _ h
  | succ b ih =>
    intro k f h; cases k with
    | zero => exact RankThreeMinimum.local_correct _ _ (by decide)
    | succ k =>
      by_cases hs : k+1≤3
      · simpa only [tower,dif_pos hs] using RankThreeMinimum.local_correct _ f hs
      · simp only [tower,dif_neg hs]; apply TernaryQuadratic.toNat_correct
        exact step_correct _ ih _ _ _ _

def solve (b : ℕ) (f : Objective n) (A : HPoly n) (h : ∀ c∈cover A,Family b c.rays.length (pullback c f)) :=
  collect (tower b) f (cover A) h
theorem solve_correct (b : ℕ) (f : Objective n) (A : HPoly n) (h) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve b f A h) := by
  simpa only [solve,(cover_correct A).2] using collect_correct _ (tower_correct b) f (cover A) h
end CubicRecursiveCones
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let claims : List Name := [`CubicRecursiveCones.fiber_at, `CubicRecursiveCones.tail_at, `CubicWeightedSquares.parts_value,
    `CubicWeightedSquares.evaluation,
    `CubicWeightedSquares.positive_model,
    `CubicWeightedSquares.cells_correct,
    `CubicWeightedSquares.split_cover,
    `CubicWeightedSquares.rows,
    `CubicWeightedSquares.signed_charts,
    `CubicWeightedSquares.solve_correct,
    `CubicSquareInput.terms_value,
    `CubicSquareInput.expanded_value,
    `CubicSquareInput.check_iff,
    `CubicSquareInput.recognized,
    `CubicSquareInput.solve_correct,
    `CubicRecursiveCones.collect_correct,
    `CubicRecursiveCones.lower_correct,
    `CubicRecursiveCones.step_correct,
    `CubicRecursiveCones.tower_correct,
    `CubicRecursiveCones.solve_correct]
  for k in claims do
    unless env.contains k do throwError "missing declaration {k}"
  let (_, result) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in result.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
