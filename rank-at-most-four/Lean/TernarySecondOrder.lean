import TernaryCoerciveCells

/-! The next homogeneous degree can confine the minimum along the zeros
of a copositive cubic. A compactness argument gives an executable search
over two natural numbers, including when the zero directions are irrational. -/
namespace TernarySecondOrder
open CubicPolyhedra IntegerLineOptimizer TernarySlices TernaryLeading TernaryCoercive
open CubicDifferences TernaryCoerciveCells

def monQ {n : ℕ} (m : Monomial n) (x : Fin n → ℝ) : ℝ :=
  match m with
  | .quadratic i j => x i*x j
  | _ => 0

noncomputable def quad (f : Objective 3) (x : Fin 3 → ℝ) :=
  (f.map fun t => (t.1:ℝ)*monQ t.2 x).sum

theorem quad_cont (f : Objective 3) : Continuous (quad f) := by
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

def sumR (x : Fin 3 → ℝ) := x 0+x 1+x 2
def liftTerm (c : ℚ) : Monomial 3 → Objective 3
  | .quadratic i j => [(c,.cubic 0 i j),(c,.cubic 1 i j),(c,.cubic 2 i j)]
  | _ => []
def liftQ (f : Objective 3) := f.flatMap fun t => liftTerm t.1 t.2
def aux (f : Objective 3) (M : ℕ) := scale M f ++ liftQ f

theorem leading_scale (f : Objective 3) (c : ℚ) (x : Fin 3 → ℝ) : form (scale c f) x=c*form f x := by
  induction f with
  | nil => simp [scale,form]
  | cons t ts ih =>
    change ((c*t.1:ℚ):ℝ)*monH t.2 x+form (scale c ts) x= (c:ℝ)*((t.1:ℝ)*monH t.2 x+form ts x)
    rw [Rat.cast_mul,ih]; ring

theorem leading_lift (f : Objective 3) (x : Fin 3 → ℝ) : form (liftQ f) x=sumR x*quad f x := by
  induction f with
  | nil => simp [liftQ,form,quad]
  | cons t ts ih =>
    rcases t with ⟨c,m⟩
    change form (liftTerm c m++liftQ ts) x=sumR x*((c:ℝ)*monQ m x+quad ts x)
    rw [leading_append,ih]
    cases m <;> simp [monQ,liftTerm,form,monH,sumR] <;> ring

theorem aux_formula (f : Objective 3) (M : ℕ) (x : Fin 3 → ℝ) :
    form (aux f M) x=M*form f x+sumR x*quad f x := by
  rw [aux,leading_append,leading_scale,leading_lift]; simp

def copositive (f : Objective 3) := ∀ x : Fin 3 → ℝ,(∀ i,0 ≤ x i) → 0 ≤ form f x
def positiveAtZeros (f : Objective 3) := ∀ x : Fin 3 → ℝ,face x → form f x=0 → 0<quad f x

theorem face_sum_pos {x : Fin 3 → ℝ} (hx : face x) : 0<sumR x := by
  obtain ⟨i,hi⟩ := hx.2
  dsimp [sumR]
  fin_cases i <;> simp at hi <;> linarith [(hx.1 0).1,(hx.1 1).1,(hx.1 2).1]

theorem regularizer (f : Objective 3) (hc : copositive f) (hp : positiveAtZeros f) :
    ∃ M : ℕ, Strict (aux f M) := by
  let q := fun x => sumR x*quad f x
  have hq : Continuous q := by
    apply Continuous.mul _ (quad_cont f)
    unfold sumR; fun_prop
  let K := {x : Fin 3 → ℝ | face x} ∩ {x | q x ≤ 0}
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

def admissible (f : Objective 3) (p : ℕ × ℕ) := gridCheck (aux f p.1) p.2=true

theorem terminates (f : Objective 3) (hc : copositive f) (hp : positiveAtZeros f) :
    ∃ p,admissible f p := by
  obtain ⟨M,hm⟩ := regularizer f hc hp
  obtain ⟨D,hd⟩ := grid_exists _ hm
  exact ⟨(M,D),hd⟩

def linWeight (c : ℚ) : Monomial 3 → ℚ
  | .linear _ => |c|
  | _ => 0
def linCost (f : Objective 3) : ℚ := (f.map fun t => linWeight t.1 t.2).sum
def qTerm (c : ℚ) (x : Point 3) : Monomial 3 → ℚ
  | .quadratic i j => c*((x i:ℚ)*x j)
  | _ => 0
def lowQ (f : Objective 3) (x : Point 3) : ℚ := (f.map fun t => qTerm t.1 x t.2).sum

theorem lowQ_eq (f : Objective 3) (x : Point 3) : (lowQ f x:ℝ)=quad f (fun i => x i) := by
  induction f with
  | nil => simp [lowQ,quad]
  | cons t ts ih =>
    rcases t with ⟨c,m⟩
    cases m <;> simp [lowQ,quad,monQ,qTerm] at ih ⊢ <;> rw [← ih]

theorem linear_bound (f : Objective 3) (x : Point 3) (hx : nonneg x) :
    evaluate f 0+lead f x+lowQ f x-linCost f*(top x:ℚ) ≤ evaluate f x := by
  induction f with
  | nil => simp [evaluate,lead,onLine,lowQ,linCost]
  | cons t ts ih =>
    rcases t with ⟨c,m⟩
    change c*m.eval 0+evaluate ts 0+(c*(m.onLine 0 x).a+lead ts x)+(qTerm c x m+lowQ ts x)-
      (linWeight c m+linCost ts)*(top x:ℚ) ≤ c*m.eval x+evaluate ts x
    have hm : c*m.eval 0+c*(m.onLine 0 x).a+qTerm c x m-linWeight c m*(top x:ℚ) ≤ c*m.eval x := by
      cases m with
      | linear i => simpa [qTerm,linWeight,Monomial.eval,Monomial.onLine] using
          BinaryCoerciveMinimum.abs_term c (x i) (top x) (by exact_mod_cast hx i) (by exact_mod_cast (top_spec x).1 i)
      | _ => simp [qTerm,linWeight,Monomial.eval,Monomial.onLine]
    rw [add_mul]; linarith only [hm,ih]

def bound (f : Objective 3) (p : ℕ × ℕ) := max p.1 ⌈3*(p.2:ℚ)*linCost f⌉₊

theorem outside (f : Objective 3) (hc : copositive f) (p : ℕ × ℕ) (h : admissible f p)
    (x : Point 3) (hx : nonneg x) (ht : (bound f p:ℤ)<top x) : evaluate f 0 ≤ evaluate f x := by
  let R : ℚ := top x
  let S : ℚ := x 0+x 1+x 2
  have hnat : (bound f p:ℤ) ≥ 0 := Int.natCast_nonneg _
  have htZ : 0<top x := hnat.trans_lt ht
  have hr : 0<R := by dsimp [R]; exact_mod_cast htZ
  have hR (i) : (x i:ℚ) ≤ R := by dsimp [R]; exact_mod_cast (top_spec x).1 i
  have hX (i) : (0:ℚ) ≤ x i := by exact_mod_cast hx i
  have hS : R ≤ S := by
    obtain ⟨i,hi⟩ := (top_spec x).2
    have he : (x i:ℚ)=R := by dsimp [R]; exact_mod_cast hi
    dsimp [S]; fin_cases i <;> simp at he <;> linarith [hX 0,hX 1,hX 2]
  have hS' : S ≤ 3*R := by dsimp [S]; linarith [hR 0,hR 1,hR 2]
  have hm' : p.1 ≤ bound f p := le_max_left .. 
  have hc' : ⌈3*(p.2:ℚ)*linCost f⌉₊ ≤ bound f p := le_max_right ..
  have hR' : (bound f p:ℚ) < R := by dsimp [R]; exact_mod_cast ht
  have hm : (p.1:ℚ) ≤ S := (show (p.1:ℚ) ≤ bound f p by exact_mod_cast hm').trans (hR'.le.trans hS)
  have hb : 3*(p.2:ℚ)*linCost f ≤ R := (Nat.le_ceil _).trans ((show (⌈3*(p.2:ℚ)*linCost f⌉₊:ℚ) ≤ bound f p by exact_mod_cast hc').trans hR'.le)
  have H : 0 ≤ lead f x := by
    have hnn := hc (fun i => (x i:ℝ)) (fun i => by change (0:ℝ) ≤ x i; exact_mod_cast hx i)
    rw [← lead_eq] at hnn; exact_mod_cast hnn
  have he : lead (aux f p.1) x=(p.1:ℚ)*lead f x+S*lowQ f x := by
    have hr' := aux_formula f p.1 (fun i => (x i:ℝ))
    rw [← lead_eq,← lead_eq,← lowQ_eq] at hr'
    dsimp [S,sumR] at hr' ⊢; exact_mod_cast hr'
  have hd : (0:ℚ)<p.2 := by exact_mod_cast (of_decide_eq_true h).1
  have hg := lead_margin _ h hx htZ
  change R^3 ≤ p.2*lead (aux f p.1) x at hg
  rw [he] at hg
  have key : R^3 ≤ (p.2:ℚ)*S*(lead f x+lowQ f x) := by
    nlinarith only [hg,mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr hm) H)]
  have pos : 0<lead f x+lowQ f x := pos_of_mul_pos_right ((pow_pos hr 3).trans_le key) (mul_nonneg hd.le (hr.le.trans hS))
  have hhigh : linCost f*R ≤ lead f x+lowQ f x := by
    apply le_of_mul_le_mul_left (a:=3*(p.2:ℚ)*R) _ (by positivity)
    nlinarith only [key,mul_le_mul_of_nonneg_right hb (sq_nonneg R),
      mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr hS') pos.le)]
  have hlow := linear_bound f x hx
  change _-linCost f*R ≤ _ at hlow
  linarith only [hlow,hhigh]

instance (f : Objective 3) (p : ℕ × ℕ) : Decidable (admissible f p) := inferInstanceAs (Decidable (_=true))

def solve (f : Objective 3) (hc : copositive f) (hp : positiveAtZeros f) : Answer (Point 3) :=
  .minimum (boxMinimum f (bound f (Encodable.choose (terminates f hc hp))))

theorem solve_correct (f : Objective 3) (hc : copositive f) (hp : positiveAtZeros f) :
    Correct (evaluate f) nonneg (solve f hc hp) := by
  let p := Encodable.choose (terminates f hc hp)
  have h := Encodable.choose_spec (terminates f hc hp)
  have hb := box_spec f (bound f p)
  refine ⟨hb.1.1,fun x hx => ?_⟩
  by_cases ht : (bound f p:ℤ)<top x
  · exact (hb.2 0 ⟨fun _ => le_rfl,fun _ => Int.natCast_nonneg _⟩).trans (outside f hc p h x hx ht)
  · exact hb.2 x ⟨hx,fun i => ((top_spec x).1 i).trans (le_of_not_gt ht)⟩

end TernarySecondOrder
