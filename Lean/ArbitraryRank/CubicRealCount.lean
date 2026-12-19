import CubicRealEuclid
import CubicRealSamples

/-! A sign condition is either strict positivity or equality to zero.
A weighted sum over distinct real roots gives its exact count. Each
step expands the corresponding indicator in 1, sign and sign². -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
open Polynomial
variable {Γ : Type} {p q : Env Γ → ℝ[X]}

def accepts (b : Bool) (r : ℝ) := if b then 0 < r else r = 0

theorem accepts_sign (b : Bool) (r : ℝ) : accepts b (sg r) ↔ accepts b r := by
  rcases lt_trichotomy r 0 with h|h|h
  · cases b <;> simp [accepts,sg_neg h,h.not_gt,h.ne]
  · simp [h]
  · cases b <;> simp [accepts,sg_pos h,h,h.ne']

def Code.accept (b : Bool) {f : Env Γ → ℝ} (a : Code f) : Test fun y => accepts b (f y) :=
  if h : b then by rw [h];exact a.pos
  else by simp only [accepts,h];exact a.vanishes

structure Condition (Γ : Type) where
  b : Bool
  poly : Env Γ → ℝ[X]
  series : Series poly

def passes (l : List (Condition Γ)) (y : Env Γ) (x : ℝ) :=
  ∀ a ∈ l, accepts a.b ((a.poly y).eval x)

def pick (b : Bool) (r s t : ℝ) : ℝ := if b then (s+t)/2 else r-t

theorem pick_sum (b : Bool) (l : Finset ℝ) (r s t : ℝ → ℝ) :
    pick b (∑ x ∈ l, r x) (∑ x ∈ l, s x) (∑ x ∈ l, t x) =
      ∑ x ∈ l, pick b (r x) (s x) (t x) := by
  cases b <;> simp only [pick,Bool.false_eq_true,ite_false,ite_true,div_eq_mul_inv,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_mul]

theorem pick_eq (b : Bool) (r s : ℝ) (h : Prop) :
    pick b (sg r * flag h) (sg (r*s) * flag h) (sg (r*s*s) * flag h) =
      sg r * flag (accepts b s ∧ h) := by
  by_cases ht : h
  · rw [sg_mul,sg_mul,sg_mul]
    rcases lt_trichotomy s 0 with hs|hs|hs
    · cases b <;> simp [ht,pick,flag,accepts,sg_neg hs,hs.ne,hs.not_gt]
    · cases b <;> simp [ht,pick,flag,accepts,hs]
    · cases b <;> simp [ht,pick,flag,accepts,sg_pos hs,hs,hs.ne']
  · simp [flag,ht,pick]

def countWith (l : List (Condition Γ)) (p q : ℝ[X]) (y : Env Γ) :=
  ∑ x ∈ zeros p, sg (q.eval x) * flag (passes l y x)

theorem count_step (a : Condition Γ) (l : List (Condition Γ)) (p q : ℝ[X]) (y : Env Γ) :
    pick a.b (countWith l p q y) (countWith l p (q*a.poly y) y)
      (countWith l p (q*a.poly y*a.poly y) y) = countWith (a::l) p q y := by
  unfold countWith
  rw [pick_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [eval_mul,pick_eq,passes,List.forall_mem_cons]

def computePick (b : Bool) {r s t : Env Γ → ℝ} (a : Code r) (c : Code s) (d : Code t) :
    Code fun y => pick b (r y) (s y) (t y) := by
  cases b
  · exact a.sub d
  · exact (c.add d).div Code.two

def count (a : Series p) : (l : List (Condition Γ)) → {u : Env Γ → ℝ[X]} → Series u →
    Code fun y => countWith l (p y) (u y) y
  | [], _, b => (a.query b).congr fun _ => by simp [countWith,passes,flag]
  | c::l, _, b =>
    (computePick c.b (count a l b) (count a l (b.mul c.series))
      (count a l ((b.mul c.series).mul c.series))).congr fun y => count_step c l _ _ y

def checkRoots (a : Series p) (l : List (Condition Γ)) :
    Test fun y => AtRoot (p y) (passes l y) := by
  refine Test.congr (count a l Series.one).pos fun y => ?_
  simp only [countWith,eval_one,sg_pos zero_lt_one,one_mul]
  rw [Finset.sum_pos_iff_of_nonneg (by intro x _;unfold flag;split <;> simp)]
  simp only [AtRoot,flag_pos]

#print axioms checkRoots
end CubicMin.RealQE
