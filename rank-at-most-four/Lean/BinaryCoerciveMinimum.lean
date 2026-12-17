import BinaryCubicDecision

/-! Exact minimization of a general rational binary cubic on the nonnegative
integer quadrant when the leading form is strictly positive on every nonzero
direction. The algorithm decides this hypothesis and constructs its own rational
margin and finite search bound. -/
namespace BinaryCoerciveMinimum
open IntegerLineOptimizer BinaryCriticalRays BinaryCubicDecision

def strict (p : RatCubic) := copositive p && (rays p).isEmpty
def PositiveLeading (p : RatCubic) : Prop :=
  ∀ x y : ℝ, 0≤x → 0≤y → 0<x+y → 0<form p x y

theorem candidate_nonzero (p : RatCubic) {u v : ℚ} (hm : (u,v)∈candidates p) : u≠0 ∨ v≠0 := by
  rcases List.mem_append.mp hm with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  · obtain ⟨q,_,he⟩ := List.mem_map.mp h
    cases he; norm_num

theorem strict_spec (p : RatCubic) : strict p=true ↔ PositiveLeading p := by
  simp only [strict,Bool.and_eq_true,copositive_correct,List.isEmpty_iff]
  constructor
  · rintro ⟨hp,hempty⟩
    have hn : Nonzero p := by
      by_contra! hz
      simp only [Nonzero,not_or,not_ne_iff] at hz
      obtain ⟨ha,hb,hc,hd⟩ := hz
      have hm : ((1,0):ℚ×ℚ)∈rays p := by simp [rays,candidates,formQ,cubic,ha,hb,hc,hd]
      simp [hempty] at hm
    intro x y hx hy hs
    apply lt_of_le_of_ne (hp _ _ hx hy)
    intro he
    rcases (zero_iff p hn hp hx hy).1 he.symm with ⟨rfl,rfl⟩|⟨u,v,hm,_⟩
    · linarith
    · simp [hempty] at hm
  · intro h
    refine ⟨fun x y hx hy => ?_,?_⟩
    · by_cases hs : x+y=0
      · have h₁ : x=0 := by linarith
        have h₂ : y=0 := by linarith
        simp [h₁,h₂,form,cubic]
      · exact (h x y hx hy (lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hs))).le
    · apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨u,v⟩ hm
      have hdata : 0≤u ∧ 0≤v ∧ formQ p u v=0 := by simpa using (List.mem_filter.mp hm).2
      have hn := candidate_nonzero p (List.mem_filter.mp hm).1
      have hs : (0:ℚ)<u+v := by
        rcases hn with hu|hv
        · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hdata.1 (Ne.symm hu)) hdata.2.1
        · exact add_pos_of_nonneg_of_pos hdata.1 (lt_of_le_of_ne hdata.2.1 (Ne.symm hv))
      have hp := h u v (by exact_mod_cast hdata.1) (by exact_mod_cast hdata.2.1) (by exact_mod_cast hs)
      rw [← cast_form,hdata.2.2] at hp
      norm_num at hp

def delta (n : ℕ) : ℚ := 1/((n:ℚ)+1)
theorem delta_pos (n : ℕ) : 0<delta n := by unfold delta; positivity

def shifted (p : RatCubic) (n : ℕ) : RatCubic :=
  {simplex p with d := (simplex p).d-delta n}

theorem shifted_spec (p : RatCubic) (n : ℕ) (r : ℝ) :
    form (shifted p n) 1 r=form p (1-r) r-delta n := by
  rw [← simplex_spec]
  simp only [shifted,form,cubic,Rat.cast_sub]; ring

theorem margin_exists (p : RatCubic) (hp : strict p=true) : ∃ n, unitTest (shifted p n)=true := by
  have hc : Continuous (fun r : ℝ => form p (1-r) r) := by unfold form cubic; fun_prop
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) hc.continuousOn
  have hμ := (strict_spec p).1 hp (1-r) r (sub_nonneg.mpr hr.2) hr.1 (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt ((form p (1-r) r)⁻¹)
  have hd : (delta n : ℝ)≤form p (1-r) r := by
    simp only [delta,Rat.cast_div,Rat.cast_one,Rat.cast_add,Rat.cast_natCast]
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).2
    have h' := (div_lt_iff₀ hμ).1 (show 1/form p (1-r) r < (n:ℝ) by simpa only [one_div] using hn)
    linarith
  refine ⟨n,(unitTest_spec _).2 (fun t ht => ?_)⟩
  rw [shifted_spec]; exact sub_nonneg.mpr (hd.trans (hm ht))

def margin (p : RatCubic) (hp : strict p=true) : ℚ := delta (Nat.find (margin_exists p hp))
theorem margin_pos (p : RatCubic) (hp : strict p=true) : 0<margin p hp := delta_pos _

theorem margin_bound (p : RatCubic) (hp : strict p=true) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    (margin p hp : ℝ)*(x+y)^3≤form p x y := by
  by_cases hz : x+y=0
  · have hx₀ : x=0 := by linarith
    have hy₀ : y=0 := by linarith
    simp [hx₀,hy₀,form,cubic]
  have hs : 0<x+y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hz)
  have ht : y/(x+y)∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg hy hs.le,(div_le_one hs).2 (by linarith)⟩
  have h := (unitTest_spec _).1 (Nat.find_spec (margin_exists p hp)) _ ht
  rw [shifted_spec,sub_nonneg] at h
  have he := homogeneous p (x+y) (1-y/(x+y)) (y/(x+y))
  rw [show (x+y)*(1-y/(x+y))=x by field_simp,show (x+y)*(y/(x+y))=y by field_simp] at he
  rw [he,mul_comm (margin p hp : ℝ)]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hs.le _)

structure Objective where
  leading : RatCubic
  xx : ℚ
  xy : ℚ
  yy : ℚ
  x : ℚ
  y : ℚ
  c : ℚ
deriving Repr

def eval (p : Objective) (z : ℕ × ℕ) : ℚ :=
  formQ p.leading z.1 z.2 + p.xx*z.1^2 + p.xy*z.1*z.2 + p.yy*z.2^2 + p.x*z.1 + p.y*z.2+p.c

def budget (p : Objective) := |p.xx| + |p.xy| + |p.yy| + |p.x| + |p.y|
def cutoff (p : Objective) (hp : strict p.leading=true) := ⌈(budget p+1)/margin p.leading hp⌉₊

theorem abs_term (a t T : ℚ) (ht : 0≤t) (hT : t≤T) : -(|a| * T) ≤ a*t := by
  have h₁ := mul_le_mul_of_nonneg_right (neg_abs_le a) ht
  have h₂ := mul_le_mul_of_nonneg_left hT (abs_nonneg a)
  linarith

theorem large_value (p : Objective) (hp : strict p.leading=true) (i j : ℕ)
    (hR : cutoff p hp ≤ i+j) (hpos : 1 ≤ i + j) : p.c ≤ eval p (i,j) := by
  let R : ℚ := i+j
  have hR1 : 1≤R := by dsimp only [R]; exact_mod_cast hpos
  have hi : (i:ℚ)≤R := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hj : (j:ℚ)≤R := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hμ := margin_pos p.leading hp
  have hcut : (budget p+1)/margin p.leading hp≤R :=
    (Nat.le_ceil _).trans (by dsimp only [R]; unfold cutoff at hR; exact_mod_cast hR)
  have hd := (div_le_iff₀ hμ).1 hcut
  have hc : margin p.leading hp*R^3≤formQ p.leading i j := by
    have h := margin_bound p.leading hp (x:=(i:ℝ)) (y:=(j:ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have he : (margin p.leading hp*R^3:ℚ) ≤ formQ p.leading i j := by
      apply (Rat.cast_le (K:=ℝ)).mp
      simpa only [R,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_natCast,cast_form] using h
    exact he
  have hsq : R≤R^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR1) (by linarith : 0≤R)]
  have h₁ := abs_term p.xx ((i:ℚ)^2) (R^2) (sq_nonneg _) (by gcongr)
  have h₂ := abs_term p.xy ((i:ℚ)*j) (R^2) (by positivity) (by rw [pow_two]; gcongr)
  have h₃ := abs_term p.yy ((j:ℚ)^2) (R^2) (sq_nonneg _) (by gcongr)
  have h₄ := abs_term p.x i (R^2) (Nat.cast_nonneg _) (hi.trans hsq)
  have h₅ := abs_term p.y j (R^2) (Nat.cast_nonneg _) (hj.trans hsq)
  have hh := mul_le_mul_of_nonneg_right hd (sq_nonneg R)
  unfold budget at hh
  change p.c≤formQ p.leading i j + p.xx*(i:ℚ)^2 + p.xy*i*j + p.yy*(j:ℚ)^2 + p.x*i + p.y*j+p.c
  nlinarith only [hc,h₁,h₂,h₃,h₄,h₅,hh,sq_nonneg R]

def boxBest (f : ℕ × ℕ → ℚ) (N : ℕ) : ℕ × ℕ :=
  let j i := best (fun y => f (i,y)) N
  let i := best (fun x => f (x,j x)) N
  (i,j i)

theorem boxBest_spec (f : ℕ × ℕ → ℚ) (N : ℕ) {i j : ℕ} (hi : i≤N) (hj : j≤N) :
    f (boxBest f N) ≤ f (i,j) := by
  let v x := best (fun y => f (x,y)) N
  exact ((best_spec (fun x => f (x,v x)) N).2 i hi).trans ((best_spec (fun y => f (i,y)) N).2 j hj)

def solve (p : Objective) : Option (ℕ × ℕ) :=
  if h : strict p.leading=true then some (boxBest (eval p) (cutoff p h)) else none

theorem solve_spec (p : Objective) :
    match solve p with
    | some z => ∀ y, eval p z ≤ eval p y
    | none => ¬PositiveLeading p.leading := by
  by_cases h : strict p.leading=true
  · rw [solve,dif_pos h]
    rintro ⟨i,j⟩
    by_cases h₁ : i≤cutoff p h <;> by_cases h₂ : j≤cutoff p h
    · exact boxBest_spec _ _ h₁ h₂
    all_goals
      have hzero := boxBest_spec (eval p) (cutoff p h) (i:=0) (j:=0) (Nat.zero_le _) (Nat.zero_le _)
      have hc : eval p (0,0)=p.c := by simp [eval,formQ,cubic]
      rw [hc] at hzero
      exact hzero.trans (large_value p h i j (by omega) (by omega))
  · rw [solve,dif_neg h]; exact fun hp => h ((strict_spec _).2 hp)

theorem solve_complete (p : Objective) (hp : PositiveLeading p.leading) :
    (solve p).isSome = true := by simp [solve,(strict_spec _).2 hp]



/-- The integer coefficients of negative leading degree give an actual
descending ray even in the presence of arbitrary rational lower terms. -/
theorem descending (g : RatCubic) (h : g.clear.neg.Positive) (B : ℚ) :
    ∃ n : ℕ, g.eval n < B := by
  have hr := g.clear.ray_correct
  rw [Cubic.ray,if_pos h] at hr
  obtain ⟨n,_,hn⟩ := hr ⌊(g.scale:ℚ)*B⌋
  have h' : (g.clear.eval n : ℚ)<(⌊(g.scale:ℚ)*B⌋:ℤ) := by exact_mod_cast hn
  rw [RatCubic.eval_clear] at h'
  exact ⟨n,(mul_lt_mul_left (by exact_mod_cast g.scale_pos : (0:ℚ)<g.scale)).mp
    (h'.trans_le (Int.floor_le _))⟩

theorem num_sign (q : ℚ) (hq : q<0) : q.num<0 := by
  have hval := (div_eq_iff (by exact_mod_cast q.den_nz : (q.den:ℚ)≠0)).mp q.num_div_den
  have hn : (q.num:ℚ)<0 := hval.trans_lt (mul_neg_of_neg_of_pos hq (by exact_mod_cast q.den_pos))
  exact_mod_cast hn

theorem clear_negative (g : RatCubic) (h : g.a<0) : g.clear.neg.Positive := by
  apply Or.inl
  change 0 < -(g.a.num*(g.b.den:ℤ)*g.c.den*g.d.den)
  apply neg_pos.mpr
  have h₁ := num_sign _ h
  have h₂ : (0:ℤ)<g.b.den := by exact_mod_cast g.b.den_pos
  have h₃ : (0:ℤ)<g.c.den := by exact_mod_cast g.c.den_pos
  have h₄ : (0:ℤ)<g.d.den := by exact_mod_cast g.d.den_pos
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h₁ h₂) h₃) h₄

def along (p : Objective) (z : ℕ × ℕ) : RatCubic :=
  ⟨natValue p.leading z,p.xx*z.1^2+p.xy*z.1*z.2+p.yy*z.2^2,p.x*z.1+p.y*z.2,p.c⟩

theorem along_eval (p : Objective) (z : ℕ × ℕ) (k : ℕ) :
    (along p z).eval k = eval p (k*z.1,k*z.2) := by
  simp only [along,RatCubic.eval,eval,natValue,formQ,cubic,Nat.cast_mul,Int.cast_natCast]; ring

theorem negative_unbounded (p : Objective) (h : copositive p.leading=false) :
    ∀ B : ℚ, ∃ z : ℕ × ℕ, eval p z<B := by
  have hg : ¬∀ z, 0≤natValue p.leading z := fun hz => by
    have := (copositive_correct _).2 ((lattice_test _).2 hz)
    simp [h] at this
  push_neg at hg
  obtain ⟨z,hz⟩ := hg
  intro B
  obtain ⟨k,hk⟩ := descending (along p z) (clear_negative _ hz) B
  exact ⟨_,(along_eval p z k) ▸ hk⟩

def decideMinimum (p : Objective) : Option (Answer (ℕ × ℕ)) :=
  if copositive p.leading then (solve p).map Answer.minimum else some .unbounded

theorem decideMinimum_sound (p : Objective) {a} (ha : decideMinimum p=some a) :
    Correct (eval p) (fun _ => True) a := by
  unfold decideMinimum at ha
  split at ha <;> rename_i h
  · cases hs : solve p with
    | none => simp [hs] at ha
    | some z =>
      rw [hs] at ha
      have he : (Answer.minimum z)=a := Option.some.inj ha
      rw [← he]
      have hz := solve_spec p
      rw [hs] at hz
      exact ⟨trivial,fun y _ => hz y⟩
  · cases ha
    exact fun B => (negative_unbounded p (Bool.eq_false_iff.mpr h) B).imp fun z hz => ⟨trivial,hz⟩

end BinaryCoerciveMinimum
