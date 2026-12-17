import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An executable exact minimum algorithm for a rational cubic in one variable on
an arbitrary rational H-polyhedron, including the empty set and the entire line.
The solver returns a lattice point whenever the minimum is finite. -/
namespace IntegerLineOptimizer

inductive Answer (X : Type*) where
  | empty
  | unbounded
  | minimum (x : X)
deriving Repr, DecidableEq

def Correct {X Y : Type*} [LinearOrder Y] (f : X → Y) (D : X → Prop) : Answer X → Prop
  | .empty => ∀ x, ¬D x
  | .unbounded => ∀ B : Y, ∃ x, D x ∧ f x < B
  | .minimum x => D x ∧ ∀ y, D y → f x ≤ f y

def merge {X Y : Type*} [LinearOrder Y] (f : X → Y) : Answer X → Answer X → Answer X
  | .unbounded, _ | _, .unbounded => .unbounded
  | .empty, r => r
  | l, .empty => l
  | .minimum x, .minimum y => if f x ≤ f y then .minimum x else .minimum y

theorem merge_correct {X Y : Type*} [LinearOrder Y] {f : X → Y} {D E : X → Prop} {a b : Answer X}
    (ha : Correct f D a) (hb : Correct f E b) :
    Correct f (fun x => D x ∨ E x) (merge f a b) := by
  cases a <;> cases b
  case minimum.minimum x y =>
    change Correct f _ (if f x ≤ f y then .minimum x else .minimum y)
    split <;> rename_i h
    · exact ⟨Or.inl ha.1, fun k hk => hk.elim (ha.2 k) (fun hy => h.trans (hb.2 k hy))⟩
    · exact ⟨Or.inr hb.1, fun k hk => hk.elim (fun hx => (le_of_not_ge h).trans (ha.2 k hx)) (hb.2 k)⟩
  all_goals simp only [Correct, merge] at *
  all_goals first
    | exact fun x h => h.elim (ha x) (hb x)
    | exact fun t => (hb t).imp fun x ⟨hx, ht⟩ => ⟨Or.inr hx, ht⟩
    | exact fun t => (ha t).imp fun x ⟨hx, ht⟩ => ⟨Or.inl hx, ht⟩
    | exact ⟨Or.inr hb.1, fun x h => h.elim (fun hx => (ha x hx).elim) (hb.2 x)⟩
    | exact ⟨Or.inl ha.1, fun x h => h.elim (ha.2 x) (fun hx => (hb x hx).elim)⟩

def best {Y : Type*} [LinearOrder Y] (f : ℕ → Y) : ℕ → ℕ
  | 0 => 0
  | n+1 => let i := best f n; if f (n+1) < f i then n+1 else i

/-- Scan in increasing order, retaining the first minimum and its value. -/
def bestScan {Y : Type*} [LinearOrder Y] (f : ℕ → Y) (k b : ℕ) (v : Y) : ℕ → ℕ
  | 0 => b
  | m+1 =>
    let w := f (k+1)
    if w<v then bestScan f (k+1) (k+1) w m else bestScan f (k+1) b v m

theorem bestScan_spec {Y : Type*} [LinearOrder Y] (f : ℕ → Y) (k m : ℕ) :
    bestScan f k (best f k) (f (best f k)) m = best f (k+m) := by
  induction m generalizing k with
  | zero => simp [bestScan]
  | succ m ih =>
    rw [show k+(m+1)=(k+1)+m by omega, ← ih (k+1)]
    simp only [bestScan,best]
    split <;> rfl

def bestTail {Y : Type*} [LinearOrder Y] (f : ℕ → Y) (n : ℕ) : ℕ :=
  bestScan f 0 0 (f 0) n

@[csimp] theorem best_eq_bestTail : @best = @bestTail := by
  funext Y order f n
  simpa only [bestTail,best,Nat.zero_add] using (bestScan_spec f 0 n).symm

theorem best_spec {Y : Type*} [LinearOrder Y] (f : ℕ → Y) (n : ℕ) :
    best f n ≤ n ∧ ∀ k ≤ n, f (best f n) ≤ f k := by
  induction n with
  | zero => simp [best]
  | succ n ih =>
    simp only [best]
    split <;> rename_i h
    · refine ⟨le_rfl, fun k hk => ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · exact le_rfl
      · exact h.le.trans (ih.2 k (by omega))
    · refine ⟨by omega, fun k hk => ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · exact le_of_not_gt h
      · exact ih.2 k (by omega)

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving Repr, DecidableEq

namespace Cubic

def eval (p : Cubic) (x : ℤ) : ℤ := ((p.a * x + p.b) * x + p.c) * x + p.d

def affine (p : Cubic) (base step : ℤ) : Cubic :=
  ⟨p.a * step^3, (3*p.a*base+p.b)*step^2, (3*p.a*base^2+2*p.b*base+p.c)*step,
   p.eval base⟩

theorem eval_affine (p : Cubic) (base step x : ℤ) :
    (p.affine base step).eval x = p.eval (base+step*x) := by
  simp only [eval, affine]; ring

def neg (p : Cubic) : Cubic := ⟨-p.a,-p.b,-p.c,-p.d⟩

theorem eval_neg (p : Cubic) (x : ℤ) : p.neg.eval x = -p.eval x := by
  simp only [neg, eval]; ring

def Positive (p : Cubic) : Prop :=
  0 < p.a ∨ (p.a = 0 ∧ 0 < p.b) ∨ (p.a = 0 ∧ p.b = 0 ∧ 0 < p.c)

instance decidablePositive (p : Cubic) : Decidable p.Positive := by unfold Positive; infer_instance

def cutoff (p : Cubic) : ℕ := p.b.natAbs + p.c.natAbs + 1

theorem tail (p : Cubic) (hp : p.Positive) (n : ℕ) (hn : p.cutoff ≤ n) :
    p.d + (n : ℤ) ≤ p.eval n := by
  have hcut : (p.b.natAbs : ℤ) + p.c.natAbs + 1 ≤ (n : ℤ) := by exact_mod_cast hn
  have hb : - (p.b.natAbs : ℤ) ≤ p.b := by omega
  have hc : - (p.c.natAbs : ℤ) ≤ p.c := by omega
  have hn1 : (1 : ℤ) ≤ n := by omega
  have hk : 1 ≤ (p.a * (n : ℤ) + p.b) * n + p.c := by
    rcases hp with ha | ⟨ha,hb'⟩ | ⟨ha,hb',hc'⟩
    · have han := mul_le_mul_of_nonneg_right (show 1 ≤ p.a by omega) (show 0 ≤ (n : ℤ) by omega)
      have hpos : 0 ≤ p.a * (n : ℤ) + p.b := by linarith
      have hmul := mul_le_mul_of_nonneg_left hn1 hpos
      linarith
    · rw [ha]; simp only [zero_mul, zero_add]
      have hm := mul_le_mul_of_nonneg_right (show 1 ≤ p.b by omega) (show 0 ≤ (n : ℤ) by omega)
      linarith
    · simp [ha,hb']; omega
  have hm := mul_le_mul_of_nonneg_right hk (show 0 ≤ (n : ℤ) by omega)
  unfold eval
  linarith

def ray (p : Cubic) : Answer ℕ :=
  if p.neg.Positive then .unbounded else .minimum (best (fun n => p.eval n) p.cutoff)

theorem ray_correct (p : Cubic) : Correct (fun n : ℕ => p.eval n) (fun _ => True) p.ray := by
  unfold ray
  split <;> rename_i h
  · intro B
    let n := max p.neg.cutoff ((p.d-B).natAbs+1)
    have ht := p.neg.tail h n (le_max_left _ _)
    have hn : (p.d-B).natAbs+1 ≤ n := le_max_right _ _
    rw [eval_neg] at ht
    change -p.d + (n : ℤ) ≤ -p.eval n at ht
    refine ⟨n, trivial, ?_⟩
    change p.eval n < B
    omega
  · refine ⟨trivial, fun n _ => ?_⟩
    have hb := (best_spec (fun m : ℕ => p.eval m) p.cutoff).2
    by_cases hn : n ≤ p.cutoff
    · exact hb n hn
    · have hstart := hb 0 (Nat.zero_le _)
      simp only [Nat.cast_zero, eval, mul_zero, zero_add] at hstart
      by_cases hp : p.Positive
      · have ht := p.tail hp n (by omega)
        exact hstart.trans (by linarith)
      · simp only [Positive, neg] at h hp
        push_neg at h hp
        have ha : p.a = 0 := by omega
        have hb' : p.b = 0 := by omega
        have hc : p.c = 0 := by omega
        simp [eval, ha, hb', hc]

end Cubic

def transport {X Y : Type*} (g : X → Y) : Answer X → Answer Y
  | .empty => .empty
  | .unbounded => .unbounded
  | .minimum x => .minimum (g x)

theorem transport_correct {X Y V : Type*} [LinearOrder V] {f : Y → V} {g : X → Y} {D : X → Prop}
    {E : Y → Prop} {a : Answer X} (h : Correct (fun x => f (g x)) D a)
    (he : ∀ y, E y ↔ ∃ x, D x ∧ g x = y) : Correct f E (transport g a) := by
  cases a with
  | empty =>
    intro y hy
    obtain ⟨x,hx,_⟩ := (he y).1 hy
    exact h x hx
  | unbounded =>
    intro B
    obtain ⟨x,hx,hb⟩ := h B
    exact ⟨g x,(he _).2 ⟨x,hx,rfl⟩,hb⟩
  | minimum x =>
    refine ⟨(he _).2 ⟨x,h.1,rfl⟩, fun y hy => ?_⟩
    obtain ⟨k,hk,rfl⟩ := (he y).1 hy
    exact h.2 k hk

def lineRay (p : Cubic) (z s : ℤ) : Answer ℤ :=
  transport (fun n : ℕ => z+s*n) ((p.affine z s).ray)

theorem lineRay_correct (p : Cubic) (z s : ℤ) :
    Correct p.eval (fun y => ∃ n : ℕ, z+s*n=y) (lineRay p z s) := by
  apply transport_correct (D := fun _ => True)
  · simpa only [Cubic.eval_affine] using (p.affine z s).ray_correct
  · simp

def box (p : Cubic) (l u : ℤ) : Answer ℤ :=
  if l ≤ u then .minimum (l + (best (fun n : ℕ => p.eval (l+n)) (u-l).toNat : ℤ))
  else .empty

theorem box_correct (p : Cubic) (l u : ℤ) :
    Correct p.eval (fun x => l ≤ x ∧ x ≤ u) (box p l u) := by
  unfold box
  split <;> rename_i h
  · obtain ⟨hi,hm⟩ := best_spec (fun n : ℕ => p.eval (l+n)) (u-l).toNat
    refine ⟨⟨by omega,by omega⟩,fun x ⟨hx,hy⟩ => ?_⟩
    have hk := hm (x-l).toNat (by omega)
    rwa [show l+((x-l).toNat : ℤ)=x by omega] at hk
  · intro x hx; exact h (hx.1.trans hx.2)

structure Interval where
  lower : Option ℤ
  upper : Option ℤ
deriving Repr, DecidableEq

def above (lo : Option ℤ) (x : ℤ) : Prop := lo.elim True (· ≤ x)
def below (hi : Option ℤ) (x : ℤ) : Prop := hi.elim True (x ≤ ·)
def Interval.mem (I : Interval) (x : ℤ) : Prop := above I.lower x ∧ below I.upper x

def intervalMin (p : Cubic) (I : Interval) : Answer ℤ :=
  match I.lower, I.upper with
  | some l, some u => box p l u
  | some l, none => lineRay p l 1
  | none, some u => lineRay p u (-1)
  | none, none => merge p.eval (lineRay p 0 1) (lineRay p 0 (-1))

theorem intervalMin_correct (p : Cubic) (I : Interval) :
    Correct p.eval I.mem (intervalMin p I) := by
  rcases I with ⟨(_|l),(_|u)⟩
  · have h := merge_correct (lineRay_correct p 0 1) (lineRay_correct p 0 (-1))
    convert h using 2
    rename_i x
    simp only [Interval.mem,above,below,Option.elim, true_and,
      zero_add,one_mul,neg_one_mul]
    constructor
    · intro _
      by_cases hx : 0 ≤ x
      · exact Or.inl ⟨x.toNat,by omega⟩
      · exact Or.inr ⟨(-x).toNat,by omega⟩
    · intro _; trivial
  · convert lineRay_correct p u (-1) using 2
    rename_i x
    change (True ∧ x ≤ u) ↔ _
    constructor
    · intro hx; exact ⟨(u-x).toNat,by simp only [neg_one_mul]; omega⟩
    · rintro ⟨k,hk⟩; simp only [neg_one_mul] at hk; exact ⟨trivial,by omega⟩
  · convert lineRay_correct p l 1 using 2
    rename_i x
    change (l ≤ x ∧ True) ↔ _
    constructor
    · intro hx; exact ⟨(x-l).toNat,by simp only [one_mul]; omega⟩
    · rintro ⟨k,hk⟩; simp only [one_mul] at hk; exact ⟨by omega,trivial⟩
  · exact box_correct p l u

structure Row where
  a : ℚ
  b : ℚ
deriving Repr, DecidableEq

def Row.holds (r : Row) (x : ℤ) : Prop := r.a * x ≤ r.b

def raiseLower (lo : Option ℤ) (k : ℤ) : Option ℤ := some (lo.elim k (max k))
def lowerUpper (hi : Option ℤ) (k : ℤ) : Option ℤ := some (hi.elim k (min k))

theorem above_raise (lo : Option ℤ) (k x : ℤ) :
    above (raiseLower lo k) x ↔ above lo x ∧ k ≤ x := by
  cases lo <;> simp [above,raiseLower,Option.elim, max_le_iff, and_comm]

theorem below_lower (hi : Option ℤ) (k x : ℤ) :
    below (lowerUpper hi k) x ↔ below hi x ∧ x ≤ k := by
  cases hi <;> simp [below,lowerUpper,Option.elim, le_min_iff, and_comm]

def cut (I : Interval) (r : Row) : Interval :=
  if 0 < r.a then {I with upper := lowerUpper I.upper ⌊r.b/r.a⌋}
  else if r.a < 0 then {I with lower := raiseLower I.lower ⌈r.b/r.a⌉}
  else if 0 ≤ r.b then I else ⟨some 1,some 0⟩

theorem cut_spec (I : Interval) (r : Row) (x : ℤ) :
    (cut I r).mem x ↔ I.mem x ∧ r.holds x := by
  unfold cut Row.holds
  split <;> rename_i ha
  · simp only [Interval.mem, below_lower, Int.le_floor]
    rw [le_div_iff₀ ha, mul_comm (x : ℚ)]; tauto
  · split <;> rename_i hn
    · simp only [Interval.mem, above_raise, Int.ceil_le]
      rw [div_le_iff_of_neg hn, mul_comm (x : ℚ)]; tauto
    · have hz : r.a=0 := by linarith
      split <;> rename_i hb
      · simp [hz,hb]
      · change (1 ≤ x ∧ x ≤ 0) ↔ _
        simp [hz,hb]; omega

def domain : List Row → Interval
  | [] => ⟨none,none⟩
  | r :: rs => cut (domain rs) r

theorem domain_spec (rs : List Row) (x : ℤ) :
    (domain rs).mem x ↔ ∀ r ∈ rs, r.holds x := by
  induction rs with
  | nil => simp [domain,Interval.mem,above,below,Option.elim]
  | cons r rs ih => simp [domain,cut_spec,ih,and_comm]

structure RatCubic where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
deriving Repr, DecidableEq

def RatCubic.eval (p : RatCubic) (x : ℤ) : ℚ := ((p.a*x+p.b)*x+p.c)*x+p.d

def RatCubic.scale (p : RatCubic) : ℕ := p.a.den*p.b.den*p.c.den*p.d.den

def RatCubic.clear (p : RatCubic) : Cubic :=
  ⟨p.a.num*p.b.den*p.c.den*p.d.den, p.b.num*p.a.den*p.c.den*p.d.den,
   p.c.num*p.a.den*p.b.den*p.d.den, p.d.num*p.a.den*p.b.den*p.c.den⟩

theorem RatCubic.scale_pos (p : RatCubic) : 0 < p.scale := by
  unfold scale
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p.a.den_pos p.b.den_pos) p.c.den_pos) p.d.den_pos

theorem RatCubic.eval_clear (p : RatCubic) (x : ℤ) :
    (p.clear.eval x : ℚ) = (p.scale : ℚ)*p.eval x := by
  have hn (q : ℚ) : (q.num : ℚ) = q*(q.den : ℚ) := by
    apply (div_eq_iff (by exact_mod_cast q.den_nz)).mp
    exact Rat.num_div_den q
  simp only [clear, Cubic.eval, eval, scale, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Nat.cast_mul, hn p.a, hn p.b, hn p.c, hn p.d]
  ring

def solve (p : RatCubic) (rs : List Row) : Answer ℤ := intervalMin p.clear (domain rs)

def OutputSpec (p : RatCubic) (rs : List Row) : Answer ℤ → Prop
  | .empty => ∀ x : ℤ, ¬(∀ r ∈ rs, r.holds x)
  | .unbounded => ∀ B : ℚ, ∃ x : ℤ, (∀ r ∈ rs, r.holds x) ∧ p.eval x < B
  | .minimum x => (∀ r ∈ rs, r.holds x) ∧ ∀ y : ℤ, (∀ r ∈ rs, r.holds y) → p.eval x ≤ p.eval y

/-- The returned witness is an integer minimizer for the original rational
objective and the original list of rational inequalities. -/
theorem solve_correct (p : RatCubic) (rs : List Row) : OutputSpec p rs (solve p rs) := by
  have h := intervalMin_correct p.clear (domain rs)
  change Correct p.clear.eval (domain rs).mem (solve p rs) at h
  have hs : 0 < (p.scale : ℚ) := by exact_mod_cast p.scale_pos
  cases he : solve p rs <;> rw [he] at h
  case empty => exact fun x hx => h x ((domain_spec rs x).2 hx)
  case unbounded =>
    intro B
    obtain ⟨x,hx,hb⟩ := h ⌊(p.scale : ℚ)*B⌋
    refine ⟨x,(domain_spec rs x).1 hx,?_⟩
    have hc : (p.clear.eval x : ℚ) < (⌊(p.scale : ℚ)*B⌋ : ℤ) := by exact_mod_cast hb
    rw [p.eval_clear] at hc
    exact (mul_lt_mul_left hs).mp (hc.trans_le (Int.floor_le _))
  case minimum x =>
    refine ⟨(domain_spec rs x).1 h.1,fun y hy => ?_⟩
    have hh : (p.clear.eval x : ℚ) ≤ (p.clear.eval y : ℚ) := by
      exact_mod_cast h.2 y ((domain_spec rs y).2 hy)
    simpa only [p.eval_clear, mul_le_mul_left hs] using hh

end IntegerLineOptimizer
