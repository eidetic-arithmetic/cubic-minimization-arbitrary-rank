import CubicRealDegree
import CubicRealIndex

/-! A bounded index algorithm. At each step either swap the arguments
or remove just one leading term. The budget 2 deg(p) + deg(q)
decreases in both cases. No branch assumes generic degrees. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
open Polynomial

def trim (p q : ℝ[X]) :=
  q - p * (C (q.leadingCoeff / p.leadingCoeff) * X ^ (q.natDegree - p.natDegree))

theorem index_trim (p q : ℝ[X]) : index p (trim p q) = index p q := by
  unfold trim
  rw [sub_eq_add_neg,← mul_neg]
  exact Finset.sum_congr rfl fun x _ => charge_add x p q _

theorem trim_lt {p q : ℝ[X]} (hp : 0 < p.natDegree) (h : p.natDegree ≤ q.natDegree) :
    (trim p q).natDegree < q.natDegree := by
  have hp' : p ≠ 0 := fun e => by simp [e] at hp
  have hq := hp.trans_le h
  have hq' : q ≠ 0 := fun e => by simp [e] at hq
  by_cases he : trim p q = 0
  · rwa [he,natDegree_zero]
  apply natDegree_lt_natDegree he
  refine degree_sub_lt_left ?_ hq' ?_
  · rw [degree_mul,degree_C_mul_X_pow _ (div_ne_zero
      (leadingCoeff_ne_zero.mpr hq') (leadingCoeff_ne_zero.mpr hp')),
      degree_eq_natDegree hq',degree_eq_natDegree hp',← Nat.cast_add,Nat.add_sub_of_le h]
  · rw [leadingCoeff_mul,leadingCoeff_mul_X_pow,leadingCoeff_C,
      mul_div_cancel₀ _ (leadingCoeff_ne_zero.mpr hp')]

def approx : ℕ → ℝ[X] → ℝ[X] → ℝ
  | 0, _, _ => 0
  | n+1, p, q =>
    if p.natDegree = 0 then 0
    else if q.natDegree < p.natDegree then
      posEnd (p*q) - negEnd (p*q) - approx n q p
    else approx n p (trim p q)

theorem approx_eq (n : ℕ) (p q : ℝ[X]) (h : 2*p.natDegree + q.natDegree ≤ n) :
    approx n p q = index p q := by
  induction n generalizing p q with
  | zero => exact (index_zero (by omega) _).symm
  | succ n ih =>
    rw [approx]
    split
    · rename_i h0
      exact (index_zero h0 q).symm
    split
    · rw [ih q p (by omega),← index_reciprocity,add_sub_cancel_right]
    · have ht := trim_lt (p := p) (q := q) (by omega) (by omega)
      rw [ih p (trim p q) (by omega),index_trim]

namespace Series
variable {Γ : Type} {p q : Env Γ → ℝ[X]}

def step (a : Series p) (b : Series q) : Series fun y => trim (p y) (q y) :=
  b.sub (a.mul ((const (b.lead.div a.lead)).mul (a.shift b)))

def run : (n : ℕ) → {r s : Env Γ → ℝ[X]} → Series r → Series s →
    Code fun y => approx n (r y) (s y)
  | 0, _, _, _, _ => Code.zero
  | n+1, _, _, a, b =>
    Test.branch (a.exactly 0) Code.zero
      (Test.branch (b.lower a)
        ((((a.mul b).front).sub (a.mul b).back).sub (run n b a))
        (run n a (a.step b)))

def computeIndex (a : Series p) (b : Series q) : Code fun y => index (p y) (q y) := by
  refine (run (2*a.bound+b.bound) a b).congr fun y => approx_eq _ _ _ ?_
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (a.degree y)) (b.degree y)

def query (a : Series p) (b : Series q) :
    Code fun y => ∑ x ∈ zeros (p y), sg ((q y).eval x) :=
  ((a.computeIndex (a.deriv.mul b)).div Code.two).congr fun y => by
    rw [tarski,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

#print axioms query
end Series
end CubicMin.RealQE
