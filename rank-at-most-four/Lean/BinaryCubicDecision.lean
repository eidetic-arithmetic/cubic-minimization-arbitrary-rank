import BinaryCriticalRays
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Encodable.Basic

/-! A decision algorithm with rational arithmetic for copositivity of an
arbitrary binary cubic, and for its integer minimum on the nonnegative quadrant.
The general inhomogeneous binary cubic has additional lower-degree terms. -/
namespace BinaryCubicDecision
open IntegerLineOptimizer BinaryCriticalRays

structure Surd where
  a : ℚ
  b : ℚ
deriving DecidableEq, Repr

def const (a : ℚ) : Surd := ⟨a,0⟩
def plus (x y : Surd) : Surd := ⟨x.a+y.a,x.b+y.b⟩
def minus (x y : Surd) : Surd := ⟨x.a-y.a,x.b-y.b⟩
def times (d : ℚ) (x y : Surd) : Surd := ⟨x.a*y.a+d*x.b*y.b,x.a*y.b+x.b*y.a⟩
noncomputable def realValue (d : ℚ) (x : Surd) : ℝ := x.a+x.b*Real.sqrt d

theorem arithmetic (d : ℚ) (hd : 0≤d) (x y : Surd) :
    realValue d (plus x y)=realValue d x+realValue d y ∧
    realValue d (minus x y)=realValue d x-realValue d y ∧
    realValue d (times d x y)=realValue d x*realValue d y := by
  have h := Real.sq_sqrt (by exact_mod_cast hd : (0:ℝ)≤d)
  simp only [realValue,plus,minus,times,Rat.cast_add,Rat.cast_sub,Rat.cast_mul]
  refine ⟨by ring,by ring,?_⟩
  linear_combination -(x.b:ℝ)*y.b*h

theorem real_const (d a : ℚ) : realValue d (const a)=a := by simp [realValue,const]

def nonnegative (d : ℚ) (x : Surd) : Bool :=
  if 0≤x.b then decide (0≤x.a ∨ x.a^2≤x.b^2*d)
  else decide (0≤x.a ∧ x.b^2*d≤x.a^2)

theorem nonnegative_spec (d : ℚ) (hd : 0≤d) (x : Surd) :
    nonnegative d x=true ↔ 0≤realValue d x := by
  let t := (x.b:ℝ)*Real.sqrt d
  have he : t^2=(x.b:ℝ)^2*d := by
    rw [show t^2=(x.b:ℝ)^2*(Real.sqrt d)^2 by dsimp [t]; ring,Real.sq_sqrt (by exact_mod_cast hd)]
  change nonnegative d x=true ↔ 0≤(x.a:ℝ)+t
  by_cases hb : 0≤x.b
  · rw [nonnegative,if_pos hb,decide_eq_true_eq]
    have ht : 0≤t := mul_nonneg (by exact_mod_cast hb) (Real.sqrt_nonneg _)
    by_cases ha : 0≤x.a
    · simp [ha,add_nonneg (show (0:ℝ)≤x.a by exact_mod_cast ha) ht]
    · simp only [ha,false_or]
      have hneg : (0:ℝ) ≤ -(x.a:ℝ) := by exact_mod_cast neg_nonneg.mpr (le_of_not_ge ha)
      have hsq := sq_le_sq₀ hneg ht
      rw [neg_sq,he] at hsq
      have hcast : x.a^2≤x.b^2*d ↔ (x.a:ℝ)^2≤(x.b:ℝ)^2*d := by exact_mod_cast Iff.rfl
      rw [hcast,hsq]; constructor <;> intro h <;> linarith
  · rw [nonnegative,if_neg hb,decide_eq_true_eq]
    have ht : t≤0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge hb) (Real.sqrt_nonneg _)
    by_cases ha : 0≤x.a
    · simp only [ha,true_and]
      have hpos : (0:ℝ)≤x.a := by exact_mod_cast ha
      have hsq := sq_le_sq₀ (neg_nonneg.mpr ht) hpos
      rw [neg_sq,he] at hsq
      have hcast : x.b^2*d≤x.a^2 ↔ (x.b:ℝ)^2*d≤(x.a:ℝ)^2 := by exact_mod_cast Iff.rfl
      rw [hcast,hsq]; constructor <;> intro h <;> linarith
    · have ha' : (x.a:ℝ)<0 := by exact_mod_cast lt_of_not_ge ha
      simp [ha,show ¬(0≤(x.a:ℝ)+t) by linarith]

def discriminant (p : RatCubic) := p.b^2-3*p.a*p.c
def rad (p : RatCubic) := max 0 (discriminant p)
theorem rad_nonneg (p : RatCubic) : 0≤rad p := le_max_left _ _

def critical (p : RatCubic) : List Surd :=
  if p.a≠0 then [⟨-p.b/(3*p.a),1/(3*p.a)⟩,⟨-p.b/(3*p.a),-1/(3*p.a)⟩]
  else if p.b≠0 then [const (-p.c/(2*p.b))] else []

def samples (p : RatCubic) : List Surd := [const 0,const 1]++critical p

def horner (d : ℚ) (p : RatCubic) (s : Surd) : Surd :=
  plus (times d (plus (times d (plus (times d (const p.a) s) (const p.b)) s) (const p.c)) s) (const p.d)

theorem horner_spec (d : ℚ) (hd : 0≤d) (p : RatCubic) (s : Surd) :
    realValue d (horner d p s)=form p 1 (realValue d s) := by
  simp only [horner,(arithmetic d hd _ _).1,(arithmetic d hd _ _).2.2,real_const,form,cubic]
  ring

def passes (p : RatCubic) (s : Surd) : Bool :=
  !(nonnegative (rad p) s && nonnegative (rad p) (minus (const 1) s)) ||
    nonnegative (rad p) (horner (rad p) p s)

def unitTest (p : RatCubic) : Bool := (samples p).all (passes p)

theorem passes_spec (p : RatCubic) (s : Surd) :
    passes p s=true ↔ realValue (rad p) s ∈ Set.Icc 0 1 → 0≤form p 1 (realValue (rad p) s) := by
  have hd := rad_nonneg p
  simp only [passes,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_imp,Bool.and_eq_true,
    nonnegative_spec _ hd,(arithmetic _ hd _ _).2.1,real_const,Rat.cast_one,horner_spec _ hd,
    Set.mem_Icc,sub_nonneg]
  by_cases h₁ : 0≤realValue (rad p) s <;> by_cases h₂ : realValue (rad p) s≤1 <;>
    simp_all [Bool.eq_false_iff,nonnegative_spec _ hd,(arithmetic _ hd _ _).2.1,real_const]

theorem critical_spec {p : RatCubic} {r : ℝ} (hd : 3*(p.a:ℝ)*r^2+2*p.b*r+p.c=0) :
    (p.a=0 ∧ p.b=0 ∧ p.c=0) ∨ ∃ s∈critical p, realValue (rad p) s=r := by
  by_cases ha : p.a=0
  · by_cases hb : p.b=0
    · left; exact ⟨ha,hb,by simpa [ha,hb] using hd⟩
    · right; refine ⟨const (-p.c/(2*p.b)),by simp [critical,ha,hb],?_⟩
      rw [real_const]; push_cast
      apply (div_eq_iff (mul_ne_zero (by norm_num) (by exact_mod_cast hb))).2
      simp [ha] at hd; linarith only [hd]
  · right
    have ha' : (p.a:ℝ)≠0 := by exact_mod_cast ha
    have he : (3*(p.a:ℝ)*r+p.b)^2=(discriminant p : ℝ) := by
      simp [discriminant]; linear_combination 3*(p.a:ℝ)*hd
    have hg : 0≤discriminant p := by exact_mod_cast (he ▸ sq_nonneg (3*(p.a:ℝ)*r+p.b))
    have hs : (Real.sqrt (rad p))^2=(3*(p.a:ℝ)*r+p.b)^2 := by
      rw [Real.sq_sqrt (by exact_mod_cast rad_nonneg p),rad,max_eq_right hg,he]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · refine ⟨⟨-p.b/(3*p.a),1/(3*p.a)⟩,by simp [critical,ha],?_⟩
      simp only [realValue,Rat.cast_div,Rat.cast_neg,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,h]
      field_simp [ha']; ring
    · refine ⟨⟨-p.b/(3*p.a),-1/(3*p.a)⟩,by simp [critical,ha],?_⟩
      simp only [realValue,Rat.cast_div,Rat.cast_neg,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,h]
      field_simp [ha']; ring

theorem unitTest_spec (p : RatCubic) : unitTest p=true ↔ ∀ r∈Set.Icc (0:ℝ) 1, 0≤form p 1 r := by
  rw [unitTest,List.all_eq_true]
  constructor
  · intro h
    have hh (s : Surd) (hs : s ∈ samples p) := (passes_spec p s).1 (h s hs)
    have endpoint (i : ℚ) (hi : i=0 ∨ i=1) : 0≤form p 1 (i:ℝ) := by
      have hm : const i∈samples p := by rcases hi with rfl|rfl <;> simp [samples]
      have ha := hh _ hm
      rw [real_const] at ha
      exact ha (by rcases hi with rfl|rfl <;> norm_num)
    have hcont : Continuous (form p 1) := by unfold form cubic; fun_prop
    obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) hcont.continuousOn
    have hmin : 0≤form p 1 r := by
      rcases eq_or_lt_of_le hr.1 with hr₀ | hr₀
      · simpa only [← hr₀,Rat.cast_zero] using endpoint 0 (Or.inl rfl)
      rcases eq_or_lt_of_le hr.2 with hr₁ | hr₁
      · simpa only [hr₁,Rat.cast_one] using endpoint 1 (Or.inr rfl)
      have hd := (hm.isLocalMin (Icc_mem_nhds hr₀ hr₁)).hasDerivAt_eq_zero (profile_derivative p r)
      rcases critical_spec hd with ⟨ha,hb,hc⟩ | ⟨s,hs,he⟩
      · simpa [form,cubic,ha,hb,hc] using endpoint 0 (Or.inl rfl)
      · simpa only [he] using hh s (List.mem_append_right _ hs) (by rwa [he])
    exact fun y hy => hmin.trans (hm hy)
  · exact fun h s _ => (passes_spec p s).2 (h _)

def simplex (p : RatCubic) : RatCubic :=
  ⟨p.a-p.b+p.c-p.d,p.b-2*p.c+3*p.d,p.c-3*p.d,p.d⟩

theorem simplex_spec (p : RatCubic) (r : ℝ) : form (simplex p) 1 r=form p (1-r) r := by
  simp [simplex,form,cubic]; ring

def copositive (p : RatCubic) : Bool := unitTest (simplex p)

theorem copositive_correct (p : RatCubic) : copositive p=true ↔ Copositive p := by
  rw [copositive,unitTest_spec]
  constructor
  · intro h x y hx hy
    by_cases hz : x+y=0
    · have hx₀ : x=0 := by linarith
      have hy₀ : y=0 := by linarith
      simp [hx₀,hy₀,form,cubic]
    · have hp : 0<x+y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hz)
      have ht : y/(x+y)∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg hy hp.le,(div_le_one hp).2 (by linarith)⟩
      have hv := h _ ht
      rw [simplex_spec] at hv
      have he := homogeneous p (x+y) (1-y/(x+y)) (y/(x+y))
      have h₁ : (x+y)*(1-y/(x+y))=x := by field_simp
      have h₂ : (x+y)*(y/(x+y))=y := by field_simp
      rw [h₁,h₂] at he
      rw [he]; exact mul_nonneg (pow_nonneg hp.le _) hv
  · intro h r hr
    rw [simplex_spec]; exact h _ _ (sub_nonneg.mpr hr.2) hr.1



def natValue (p : RatCubic) (z : ℕ × ℕ) : ℚ := formQ p z.1 z.2

theorem lattice_test (p : RatCubic) : Copositive p ↔ ∀ z, 0≤natValue p z := by
  constructor
  · intro h z
    have hh := h (z.1:ℝ) (z.2:ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hc : ((natValue p z):ℝ)=form p (z.1:ℝ) (z.2:ℝ) := by
      simp only [natValue,cast_form,Rat.cast_natCast]
    rw [← hc] at hh
    exact_mod_cast hh
  · intro h
    classical
    have sqRat (q : ℚ) : 0≤form p 1 ((q:ℝ)^2) := by
      let z := (q.den^2,q.num.natAbs^2)
      have hn : (0:ℝ)≤(natValue p z:ℝ) := by exact_mod_cast h z
      rw [natValue,cast_form] at hn
      simp only [z,Nat.cast_pow,Rat.cast_pow,Rat.cast_natCast] at hn
      have hq : (q.den:ℝ)≠0 := by exact_mod_cast q.den_nz
      have hs : (q.den:ℝ)^2*(q:ℝ)^2 = ((q.num.natAbs:ℕ):ℝ)^2 := by
        have habs : (q.num.natAbs : ℝ)=|(q.num:ℝ)| := by
          calc
            _ = ((q.num.natAbs : ℤ) : ℝ) := (Int.cast_natCast q.num.natAbs).symm
            _ = _ := by rw [Int.natCast_natAbs,Int.cast_abs]
        rw [Rat.cast_def,habs,sq_abs]
        field_simp
      have he := homogeneous p ((q.den:ℝ)^2) 1 ((q:ℝ)^2)
      rw [mul_one,hs] at he
      rw [he] at hn
      exact (mul_nonneg_iff_of_pos_left (pow_pos (sq_pos_of_ne_zero hq) _)).mp hn
    have sqReal (r : ℝ) : 0≤form p 1 (r^2) := by
      apply le_of_not_gt
      intro hn
      have hopen : IsOpen {t : ℝ | form p 1 (t^2)<0} := by
        apply isOpen_lt _ continuous_const
        unfold form cubic; fun_prop
      obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨r,hn⟩
      exact (not_lt_of_ge (sqRat q)) hq
    intro x y hx hy
    by_cases hz : x=0
    · subst x
      have hn := h (0,1)
      have hp : 0≤p.a := by simpa [natValue,formQ,cubic] using hn
      simpa [form,cubic] using mul_nonneg (by exact_mod_cast hp : (0:ℝ)≤p.a) (pow_nonneg hy 3)
    · have hx' := lt_of_le_of_ne hx (Ne.symm hz)
      have hr := sqReal (Real.sqrt (y/x))
      rw [Real.sq_sqrt (div_nonneg hy hx)] at hr
      have he := homogeneous p x 1 (y/x)
      rw [mul_one,show x*(y/x)=y by field_simp] at he
      rw [he]
      exact mul_nonneg (pow_nonneg hx _) hr

def integerMinimum (p : RatCubic) : Answer (ℕ × ℕ) :=
  if copositive p then .minimum (0,0) else .unbounded

theorem integerMinimum_correct (p : RatCubic) :
    Correct (natValue p) (fun _ => True) (integerMinimum p) := by
  by_cases h : copositive p=true
  · rw [integerMinimum,if_pos h]
    refine ⟨trivial,fun z _ => ?_⟩
    simpa only [show natValue p (0,0)=0 by simp [natValue,formQ,cubic]] using
      (lattice_test p).1 ((copositive_correct p).1 h) z
  · rw [integerMinimum,if_neg h]
    have hneg : ¬∀ z, 0≤natValue p z := fun hn => h ((copositive_correct _).2 ((lattice_test _).2 hn))
    push_neg at hneg
    obtain ⟨z,hz⟩ := hneg
    intro B
    obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (B/natValue p z))
    have hk1 : (1:ℚ)≤k := (le_max_left _ _).trans hk.le
    have hlt := (div_lt_iff_of_neg hz).1 ((le_max_right _ _).trans_lt hk)
    have hpow : (k:ℚ)≤(k:ℚ)^3 := by
      have ha := mul_nonneg (sub_nonneg.mpr hk1) (sq_nonneg (k:ℚ))
      have hb := mul_nonneg (sub_nonneg.mpr hk1) (show (0:ℚ)≤k by positivity)
      nlinarith only [ha,hb]
    have hscale : natValue p (k*z.1,k*z.2)=(k:ℚ)^3*natValue p z := by
      simp only [natValue,formQ,cubic,Nat.cast_mul]; ring
    exact ⟨_,trivial,hscale.trans_lt ((mul_le_mul_of_nonpos_right hpow hz.le).trans_lt hlt)⟩

end BinaryCubicDecision
