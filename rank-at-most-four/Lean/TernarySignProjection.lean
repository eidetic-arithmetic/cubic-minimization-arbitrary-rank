import RationalPolynomialMesh
import BinaryCubicDecision

/-! Eliminate the vertical variable from a cubic on the unit interval.
All branches of the binary stationary-point test are polynomial sign tests
in the base parameter. -/
namespace TernarySignProjection
open RationalPolynomialMesh IntegerLineOptimizer BinaryCubicDecision
local infixl:65 " +ₚ " => add
local infixl:68 " *ₚ " => mul
local infixl:65 " -ₚ " => sub

inductive Test where
  | ge (p : Coeffs)
  | both (a b : Test)
  | either (a b : Test)
  | neg (a : Test)

def Test.eval (x : ℚ) : Test → Bool
  | .ge p => decide (0≤val p x)
  | .both a b => a.eval x && b.eval x
  | .either a b => a.eval x || b.eval x
  | .neg a => !(a.eval x)
def Test.atoms : Test → List Coeffs
  | .ge p => [p]
  | .both a b | .either a b => a.atoms++b.atoms
  | .neg a => a.atoms

theorem Test.agree (f : Test) (x y : ℚ)
    (h : ∀ p∈f.atoms,(0≤val p x ↔ 0≤val p y)) : f.eval x=f.eval y := by
  induction f with
  | ge p => simp [Test.eval,h p (by simp [Test.atoms])]
  | both a b i j =>
    rw [Test.eval,Test.eval,i (fun p hp => h p (List.mem_append_left _ hp)),j (fun p hp => h p (List.mem_append_right _ hp))]
  | either a b i j =>
    rw [Test.eval,Test.eval,i (fun p hp => h p (List.mem_append_left _ hp)),j (fun p hp => h p (List.mem_append_right _ hp))]
  | neg a i => simp [Test.eval,i h]

def iteT (p yes no : Test) := Test.either (.both p yes) (.both (.neg p) no)
def isZero (p : Coeffs) := Test.both (.ge p) (.ge (sub [] p))
abbrev Pair := Coeffs × Coeffs

def plusS (a b : Pair) : Pair := (a.1+ₚb.1,a.2+ₚb.2)
def minusS (a b : Pair) : Pair := (a.1-ₚb.1,a.2-ₚb.2)
def timesS (d : Coeffs) (a b : Pair) : Pair := (a.1*ₚb.1+ₚd*ₚa.2*ₚb.2,a.1*ₚb.2+ₚa.2*ₚb.1)
def sc (p : Coeffs) : Pair := (p,[])
def nn (d : Coeffs) (z : Pair) : Test :=
  let a := z.1; let b := z.2
  iteT (.ge b) (.either (.ge a) (.ge (b*ₚb*ₚd-ₚa*ₚa))) (.both (.ge a) (.ge (a*ₚa-ₚb*ₚb*ₚd)))

structure Profile where
  a : Coeffs
  b : Coeffs
  c : Coeffs
  d : Coeffs

def Profile.atQ (p : Profile) (x : ℚ) : RatCubic := ⟨val p.a x,val p.b x,val p.c x,val p.d x⟩

def pairAt (z : Pair) (x : ℚ) : Surd := ⟨val z.1 x,val z.2 x⟩

theorem val_at (p : Coeffs) (x : ℚ) : val p x=(poly p).eval x := by
  induction p with
  | nil => simp [val,poly]
  | cons a p ih => change a+x*val p x= _; simp [poly,ih]

@[simp] theorem at_add (p q : Coeffs) (x : ℚ) : val (add p q) x=val p x+val q x := by simp [val_at,poly_add]
@[simp] theorem at_mul (p q : Coeffs) (x : ℚ) : val (mul p q) x=val p x*val q x := by simp [val_at,poly_mul]
@[simp] theorem at_sub (p q : Coeffs) (x : ℚ) : val (sub p q) x=val p x-val q x := by
  rw [val_at,sub,poly_add,poly_scale]; simp [val_at]; ring
@[simp] theorem at_nil (x : ℚ) : val [] x=0 := rfl
@[simp] theorem at_const (a x : ℚ) : val [a] x=a := by simp [val]
@[simp] theorem ite_eval (p a b : Test) (x : ℚ) : (iteT p a b).eval x=if p.eval x then a.eval x else b.eval x := by
  cases h : p.eval x <;> simp [iteT,Test.eval,h]
@[simp] theorem zero_eval (p : Coeffs) (x : ℚ) : (isZero p).eval x=decide (val p x=0) := by
  simp only [isZero,Test.eval,at_sub,at_nil,zero_sub,neg_nonneg,← Bool.decide_and]
  by_cases hz : val p x=0
  · simp [hz]
  · have hn : ¬(0≤val p x ∧ val p x≤0) := fun t => hz (le_antisymm t.2 t.1)
    simp [hz,hn]
@[simp] theorem nn_eval (d : Coeffs) (z : Pair) (x : ℚ) : (nn d z).eval x=nonnegative (val d x) (pairAt z x) := by
  simp [nn,Test.eval,nonnegative,pairAt,sq,sub_nonneg,Bool.decide_or,Bool.decide_and,mul_assoc]
@[simp] theorem plus_eval (a b : Pair) (x : ℚ) : pairAt (plusS a b) x=plus (pairAt a x) (pairAt b x) := by simp [pairAt,plusS,plus]
@[simp] theorem minus_eval (a b : Pair) (x : ℚ) : pairAt (minusS a b) x=minus (pairAt a x) (pairAt b x) := by simp [pairAt,minusS,minus]
@[simp] theorem times_eval (d : Coeffs) (a b : Pair) (x : ℚ) : pairAt (timesS d a b) x=times (val d x) (pairAt a x) (pairAt b x) := by simp [pairAt,timesS,times]
@[simp] theorem const_eval (p : Coeffs) (x : ℚ) : pairAt (sc p) x=const (val p x) := by simp [pairAt,sc,const]

/-- The numerator is a surd. The positive denominator is shared by both
components, so the cubic and the two endpoint inequalities can be cleared. -/
def candidate (p : Profile) (d h : Coeffs) (v : Pair) : Test :=
  let h2 := h*ₚh; let h3 := h2*ₚh
  let polyValue := plusS (timesS d (plusS (timesS d (plusS (timesS d (sc p.a) v) (sc (p.b*ₚh))) v)
    (sc (p.c*ₚh2))) v) (sc (p.d*ₚh3))
  .either (.neg (.both (nn d v) (nn d (minusS (sc h) v)))) (nn d polyValue)

private theorem bool_imp (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by
  cases a <;> cases b <;> decide

theorem candidate_spec (p : Profile) (d h : Coeffs) (v : Pair) (x : ℚ)
    (hd : 0≤val d x) (hh : 0<val h x) :
    (candidate p d h v).eval x=true ↔
      let r := realValue (val d x) (pairAt v x)/(val h x:ℝ)
      r∈Set.Icc (0:ℝ) 1 → 0≤BinaryCriticalRays.form (p.atQ x) 1 r := by
  let V := realValue (val d x) (pairAt v x)
  let H : ℝ := val h x
  have hp : 0<H := by dsimp [H]; exact_mod_cast hh
  have H3 : 0<H^3 := pow_pos hp 3
  have bounds : 0≤V ∧ 0≤H-V ↔ V/H∈Set.Icc (0:ℝ) 1 := by
    simp only [Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp,zero_mul,one_mul,sub_nonneg]
  have formula : 0≤((((p.atQ x).a:ℝ)*V+(p.atQ x).b*H)*V+(p.atQ x).c*H^2)*V+(p.atQ x).d*H^3 ↔
      0≤BinaryCriticalRays.form (p.atQ x) 1 (V/H) := by
    have eq : ((((p.atQ x).a:ℝ)*V+(p.atQ x).b*H)*V+(p.atQ x).c*H^2)*V+(p.atQ x).d*H^3=
        BinaryCriticalRays.form (p.atQ x) 1 (V/H)*H^3 := by
      simp only [BinaryCriticalRays.form,BinaryCriticalRays.cubic]
      field_simp [hp.ne']; ring
    rw [eq]; exact mul_nonneg_iff_of_pos_right H3
  dsimp only
  simp only [candidate,Test.eval,bool_imp,Bool.and_eq_true,nn_eval,plus_eval,minus_eval,times_eval,const_eval,at_mul]
  simp only [Bool.eq_false_iff,nonnegative_spec _ hd,(arithmetic _ hd _ _).1,
    (arithmetic _ hd _ _).2.1,(arithmetic _ hd _ _).2.2,real_const,Rat.cast_mul]
  apply imp_congr bounds
  convert formula using 2 <;> simp [Profile.atQ,H] <;> ring


def checkedProfile (p : Profile) (d : Coeffs) : Test :=
  let endpoints := Test.both (.ge p.d) (.ge (p.a+ₚp.b+ₚp.c+ₚp.d))
  let qa := [3]*ₚp.a
  let qb := [2]*ₚp.b
  let cub (s : Coeffs) := candidate p d (qa*ₚqa) (([]-ₚp.b)*ₚqa,s*ₚqa)
  let quadratic := candidate p d (qb*ₚqb) (([]-ₚp.c)*ₚqb,[])
  .both endpoints (iteT (isZero p.a) (iteT (isZero p.b) (.ge []) quadratic)
    (.both (cub [1]) (cub [-1])))

def unitFormula (p : Profile) : Test :=
  let d := p.b*ₚp.b-ₚ[3]*ₚp.a*ₚp.c
  iteT (.ge d) (checkedProfile p d) (checkedProfile p [])

def formQat (p : RatCubic) (q : ℚ) := BinaryCriticalRays.formQ p 1 q

theorem check_spec (p : Profile) (D : Coeffs) (x : ℚ)
    (he : val D x=rad (p.atQ x)) :
    (checkedProfile p D).eval x=true ↔ unitTest (p.atQ x)=true := by
  let P := p.atQ x
  have hn : 0≤val D x := he ▸ rad_nonneg _
  have endpoint (q : ℚ) (hq : q=0 ∨ q=1) : passes P (const q)=true ↔ 0≤formQat P q := by
    rw [passes_spec,real_const]
    have inside : (q:ℝ)∈Set.Icc 0 1 := by rcases hq with rfl|rfl <;> norm_num
    simp only [inside,true_implies]
    have eq := BinaryCriticalRays.cast_form P 1 q
    rw [Rat.cast_one] at eq; rw [← eq]; exact_mod_cast Iff.rfl
  have cub (s : ℚ) (ha : P.a≠0) :
      (candidate p D (([3]*ₚp.a)*ₚ([3]*ₚp.a)) (([]-ₚp.b)*ₚ([3]*ₚp.a),[s]*ₚ([3]*ₚp.a))).eval x=true ↔
        passes P ⟨-P.b/(3*P.a),s/(3*P.a)⟩=true := by
    have nz : 3*P.a≠0 := mul_ne_zero (by decide) ha
    have pos : 0<val (([3]*ₚp.a)*ₚ([3]*ₚp.a)) x := by
      simpa [P,Profile.atQ] using (mul_self_pos.mpr nz)
    rw [candidate_spec _ _ _ _ _ hn pos,passes_spec]
    apply Iff.of_eq; apply congrArg (fun t : ℝ => t∈Set.Icc (0:ℝ) 1 → 0≤BinaryCriticalRays.form P 1 t)
    dsimp only [realValue,pairAt]
    simp only [at_mul,at_sub,at_const,at_nil,zero_sub,he,Rat.cast_mul,Rat.cast_neg,
      Rat.cast_ofNat,Rat.cast_div]
    change _=_
    have hnz : (3:ℝ)*(P.a:ℝ)≠0 := by exact_mod_cast nz
    dsimp [P,Profile.atQ] at hnz ⊢
    field_simp [hnz]; ring
  have quad (hb : P.b≠0) :
      (candidate p D (([2]*ₚp.b)*ₚ([2]*ₚp.b)) (([]-ₚp.c)*ₚ([2]*ₚp.b),[])).eval x=true ↔
        passes P (const (-P.c/(2*P.b)))=true := by
    have nz : 2*P.b≠0 := mul_ne_zero (by decide) hb
    have pos : 0<val (([2]*ₚp.b)*ₚ([2]*ₚp.b)) x := by simpa [P,Profile.atQ] using (mul_self_pos.mpr nz)
    rw [candidate_spec _ _ _ _ _ hn pos,passes_spec,real_const]
    apply Iff.of_eq; apply congrArg (fun t : ℝ => t∈Set.Icc (0:ℝ) 1 → 0≤BinaryCriticalRays.form P 1 t)
    simp [realValue,pairAt,P,Profile.atQ]
    have hnz : (2:ℝ)*(P.b:ℝ)≠0 := by exact_mod_cast nz
    dsimp [P,Profile.atQ] at hnz ⊢
    field_simp [hnz]; ring
  have e0 := endpoint 0 (Or.inl rfl)
  have e1 := endpoint 1 (Or.inr rfl)
  simp [formQat,BinaryCriticalRays.formQ,BinaryCriticalRays.cubic] at e0 e1
  change _ ↔ unitTest P=true
  have ea : val p.a x=P.a := rfl
  have eb : val p.b x=P.b := rfl
  have ec : val p.c x=P.c := rfl
  have ed : val p.d x=P.d := rfl
  by_cases ha : P.a=0
  · by_cases hb : P.b=0
    · simp [checkedProfile,Test.eval,ea,eb,ec,ed,unitTest,samples,critical,ha,hb,e0,e1,and_assoc]
    · simp only [checkedProfile,Test.eval,ite_eval,zero_eval,at_add,ea,eb,ec,ed,ha,hb,
        decide_true,decide_false,if_true,if_false,Bool.and_eq_true,decide_eq_true_eq,
        unitTest,samples,critical,ne_eq,not_true_eq_false,not_false_eq_true,
        List.cons_append,List.nil_append,List.all_cons,List.all_nil,and_true,quad hb,e0,e1]
      simp [ha,hb,and_assoc]
      exact fun _ _ => Bool.eq_iff_iff.mpr (quad hb)
  · simp only [checkedProfile,Test.eval,ite_eval,zero_eval,at_add,ea,eb,ec,ed,ha,decide_false,
      if_false,if_true,Bool.and_eq_true,decide_eq_true_eq,unitTest,samples,critical,ha,
      List.cons_append,List.nil_append,List.all_cons,List.all_nil,and_true,cub 1 ha,cub (-1) ha,e0,e1]
    simp [ha,and_assoc]
    intro _ _; simpa using and_congr (cub 1 ha) (cub (-1) ha)

theorem unit_spec (p : Profile) (x : ℚ) : (unitFormula p).eval x=true ↔ unitTest (p.atQ x)=true := by
  unfold unitFormula
  simp only [ite_eval,Test.eval,at_sub,at_mul,at_const,decide_eq_true_eq]
  split
  · rename_i h; apply check_spec
    simp only [at_sub,at_mul,at_const,rad,discriminant,Profile.atQ,sq,max_eq_right h]
  · rename_i h; apply check_spec
    simp only [at_nil,rad,discriminant,Profile.atQ,sq,max_eq_left (le_of_not_ge h)]

end TernarySignProjection
