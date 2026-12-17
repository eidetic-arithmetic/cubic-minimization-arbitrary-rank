import CubicFieldNormChart

/-! A fifth rational halfspace accommodates a nonconstant linear change of
objective under a contracting lattice substitution. -/
namespace TernaryAffineDescent
open CubicPolyhedra IntegerLineOptimizer RationalProjection OneRecessionDirection
open TernaryLeading TernaryUnitDescent TernaryUnitSearch TernarySlices CubicOrthantReduction

abbrev Weights := Fin 3 → ℚ
def linearR (r : Weights) (x : Fin 3 → ℝ) := ∑ i,(r i:ℝ)*x i
def affine (q : ℚ) (r : Weights) : Objective 3 :=
  [(q,.constant),(-r 0,.linear 0),(-r 1,.linear 1),(-r 2,.linear 2)]

theorem eval_affine (q : ℚ) (r : Weights) (x : Point 3) :
    evaluate (affine q r) x=q-dot r (rational x) := by
  simp [affine,evaluate,Monomial.eval,dot,rational,Fin.sum_univ_three]; ring

def extra (q : ℚ) (r : Weights) : HPoly 3 := ⟨r,q⟩ :: orthant 3
def domains (B : Rows) (s : Point 3) (q : ℚ) (r : Weights) := extra q r :: shell B s

theorem extra_spec (q : ℚ) (r : Weights) (x : Point 3) :
    inPoly (extra q r) (rational x) ↔ dot r (rational x)≤q ∧ nonneg x := by
  simp only [extra,inPoly,List.forall_mem_cons]; exact and_congr_right (fun _ => orthant_spec x)

theorem domains_spec (B : Rows) (s : Point 3) (q : ℚ) (r : Weights) (x : Point 3) :
    Covered (domains B s q r) x ↔ inPoly (extra q r) (rational x) ∨ Covered (shell B s) x := by
  simp [Covered,domains,or_and_right,exists_or]

def changes (f : Objective 3) (B : Rows) (s : Point 3) (q : ℚ) (r : Weights) :=
  TernaryCubicOptimizer.same (pullback (affineCell B s) f) (f++affine q r)

theorem changes_of_values (f : Objective 3) (B : Rows) (s : Point 3) (q : ℚ) (r : Weights)
    (h : ∀ x,evaluate f (image B s x)=evaluate f x+(q-dot r (rational x))) :
    changes f B s q r=true := by
  apply same_of_values; intro z
  rw [pullback_eval,show (affineCell B s).anchor=s from rfl,affine_param,h,eval_append,eval_affine]

theorem changes_sound {f : Objective 3} {B s q r} (h : changes f B s q r=true) {x : Point 3} (hx : nonneg x) :
    evaluate f (image B s x)=evaluate f x+(q-dot r (rational x)) := by
  let z : Fin 3 → ℕ := fun i => (x i).toNat
  have he : intPoint z=x := by funext i; exact Int.toNat_of_nonneg (hx i)
  have hh := TernaryCubicOptimizer.same_eval h (intPoint z)
  rw [pullback_eval,show (affineCell B s).anchor=s from rfl,affine_param,eval_append,eval_affine,he] at hh
  exact hh

def positiveChange (f : Objective 3) (r : Weights) :=
  ∀ x : Fin 3 → ℝ,(∀ i,0≤x i) → x≠0 → form f x≤0 → 0<linearR r x

theorem domains_positive (f : Objective 3) (B : Rows) (s : Point 3) (q : ℚ) (r : Weights)
    (hc : contracts f B) (hp : positiveChange f r) (A) (ha : A∈domains B s q r) :
    TernaryCoerciveCells.onCone f A := by
  rcases List.mem_cons.mp ha with rfl|hm
  · intro x hx hn; by_contra! hz
    have ho : x∈realRecession (orthant 3) := fun a ha => hx a (List.mem_cons_of_mem _ ha)
    exact (not_lt_of_ge (hx _ List.mem_cons_self)) (hp x (orthant_rec ho) hn hz)
  · exact shell_positive f B s hc A hm

theorem dominates (f : Objective 3) (B : Rows) (s : Point 3) (q : ℚ) (r : Weights)
    (h : changes f B s q r=true) : ∀ x,nonneg x →
      ∃ y,Covered (domains B s q r) y ∧ evaluate f y≤evaluate f x := by
  intro x; induction x using (measure (fun x => (size x).toNat)).wf.induction with
  | h x ih =>
    intro hx; by_cases hd : Covered (domains B s q r) x
    · exact ⟨x,hd,le_rfl⟩
    have hbad := mt (domains_spec B s q r x).2 hd
    have hs := mt (shell_spec B s x).2 (fun hs => hbad (Or.inr hs))
    have hy : nonneg (image B s x) := by by_contra hy; exact hs ⟨hx,Or.inl hy⟩
    have hlt : size (image B s x)<size x := lt_of_not_ge (fun hl => hs ⟨hx,Or.inr hl⟩)
    have hpos : 0≤size (image B s x) := Finset.sum_nonneg (fun i _ => hy i)
    have hr : q<dot r (rational x) := lt_of_not_ge (fun hr => hbad (Or.inl ((extra_spec ..).2 ⟨hr,hx⟩)))
    obtain ⟨y,hm,he⟩ := ih (image B s x) (show (size (image B s x)).toNat<(size x).toNat by omega) hy
    exact ⟨y,hm,he.trans (by rw [changes_sound h hx]; linarith)⟩

abbrev Trial := Rows × Point 3 × ℚ × Weights × ℕ
def accept (f : Objective 3) (g : Trial) : Bool :=
  let (B,s,q,r,H) := g
  changes f B s q r && (domains B s q r).all (checkDomain f H)

def hasChange (f : Objective 3) := ∃ B s q r,changes f B s q r=true ∧ contracts f B ∧ positiveChange f r

theorem terminates (f : Objective 3) (h : hasChange f) : ∃ g,accept f g=true := by
  obtain ⟨B,s,q,r,hi,hc,hp⟩ := h
  obtain ⟨H,hh⟩ := finite_bound (domains B s q r) (fun N A => checkDomain f N A=true)
    (fun _ _ hn A => check_mono f A hn)
    (fun A hm => check_exists f A (domains_positive f B s q r hc hp A hm))
  exact ⟨(B,s,q,r,H),Bool.and_eq_true_iff.mpr ⟨hi,List.all_eq_true.mpr hh⟩⟩

def result (f : Objective 3) (g : Trial) (h : accept f g=true) : Answer (Point 3) :=
  let (B,s,q,r,H) := g
  pieces f H (domains B s q r) (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2)

theorem result_correct (f : Objective 3) (g : Trial) (h : accept f g=true) :
    Correct (evaluate f) nonneg (result f g h) := by
  obtain ⟨B,s,q,r,H⟩ := g
  apply BinaryQuadraticMinimum.dominated (pieces_correct f H (domains B s q r) (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2))
  · intro x hx
    rcases (domains_spec ..).1 hx with he|hs
    · exact ((extra_spec ..).1 he).2
    · exact ((shell_spec ..).1 hs).1
  · exact dominates f B s q r (Bool.and_eq_true_iff.mp h).1

def solve (f : Objective 3) (h : hasChange f) : Answer (Point 3) :=
  result f _ (Encodable.choose_spec (terminates f h))

theorem solve_correct (f : Objective 3) (h : hasChange f) :
    Correct (evaluate f) nonneg (solve f h) := result_correct ..

def perturbed (g : Objective 3) (w : Weights) (b : ℚ) := g++affine b (-w)

theorem perturb_value (g : Objective 3) (w : Weights) (b : ℚ) (x : Point 3) :
    evaluate (perturbed g w b) x=evaluate g x+(b+dot w (rational x)) := by
  rw [perturbed,eval_append,eval_affine,neg_dot,sub_neg_eq_add]

theorem perturb_leading (g : Objective 3) (w : Weights) (b : ℚ) (x : Fin 3 → ℝ) :
    form (perturbed g w b) x=form g x := by
  rw [perturbed,TernaryCoerciveCells.leading_append]; simp [affine,form,monH]

def remainder (B : Rows) (w : Weights) : Weights := fun j => w j-∑ i,w i*(B i j:ℚ)

theorem affine_change (B : Rows) (s x : Point 3) (w : Weights) :
    dot w (rational (image B s x))=dot w (rational x)+
      (dot w (rational s)-dot (remainder B w) (rational x)) := by
  simp [dot,rational,remainder,image,IntegerPolyhedronFeasibility.sumZ,Fin.sum_univ_three]
  ring

theorem real_change (B : Rows) (x : Fin 3 → ℝ) (w : Weights) :
    linearR (remainder B w) x=linearR w x-linearR w (realImage B x) := by
  simp [linearR,remainder,realImage,Fin.sum_univ_three]; ring

theorem real_scale (w : Weights) (x : Fin 3 → ℝ) (a : ℝ) :
    linearR w (a • x)=a*linearR w x := by
  simp [linearR,Fin.sum_univ_three]; ring

variable {K : Type*} [Field K] [NumberField K]

theorem hasChange_of_chart (g : Objective 3) (w : Weights) (b : ℚ)
    (c : CubicFieldNormChart.Chart K g) (hw : positiveChange g w) : hasChange (perturbed g w b) := by
  obtain ⟨B,s,a,hp,hlt,hi,heig⟩ := CubicFieldNormChart.axis_action g c
  refine ⟨B,s,dot w (rational s),remainder B w,?_,?_,?_⟩
  · apply changes_of_values; intro x
    rw [perturb_value,perturb_value,hi,affine_change]; ring
  · intro x hx hn hz
    rw [perturb_leading] at hz
    obtain ⟨he,hx'⟩ := heig x hx hn hz
    rw [he]
    constructor
    · exact fun i => mul_pos hp (hx' i)
    · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
      exact mul_lt_of_lt_one_left (Finset.sum_pos (fun i _ => hx' i) Finset.univ_nonempty) hlt
  · intro x hx hn hz
    rw [perturb_leading] at hz
    obtain ⟨he,_⟩ := heig x hx hn hz
    rw [real_change,he,real_scale]
    exact sub_pos.mpr (mul_lt_of_lt_one_left (hw x hx hn hz) hlt)

def chartSolve (g : Objective 3) (w : Weights) (b : ℚ)
    (c : Nonempty (CubicFieldNormChart.Chart K g)) (hw : positiveChange g w) :=
  solve (perturbed g w b) (c.elim (fun p => hasChange_of_chart g w b p hw))

theorem chartSolve_correct (g : Objective 3) (w : Weights) (b : ℚ)
    (c : Nonempty (CubicFieldNormChart.Chart K g)) (hw : positiveChange g w) :
    Correct (evaluate (perturbed g w b)) nonneg (chartSolve g w b c hw) := solve_correct ..

end TernaryAffineDescent
