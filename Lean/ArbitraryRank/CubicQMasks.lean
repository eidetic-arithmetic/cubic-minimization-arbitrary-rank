import CubicQConvolution

/-! A division-free sign expansion with two choices per polynomial. The sum of signs is nonnegative and detects precisely the accepted points. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
open Polynomial
open RealQE (sg sg_pos sg_neg sg_mul accepts)
variable {A B C : Zone}

namespace Mask

def lower (b : Bool) (p : ℝ[X]) := if b then p else 1
def upper (b : Bool) (p : ℝ[X]) := if b then p*p else -1*p*p

def weight (b : Bool) (p : ℝ[X]) (x : ℝ) :=
  sg ((lower b p).eval x) + sg ((upper b p).eval x)

theorem sign (b : Bool) (p : ℝ[X]) (x : ℝ) :
    0 ≤ weight b p x ∧ (0 < weight b p x ↔ accepts b (p.eval x)) := by
  unfold weight lower upper
  rcases lt_trichotomy (p.eval x) 0 with h|h|h
  · cases b <;> simp [sg_mul,sg_neg h,sg_neg (neg_lt_zero.mpr (mul_self_pos.mpr h.ne)),sg_pos zero_lt_one,
      accepts,h.ne,h.not_gt]
  · cases b <;> simp [h,sg_pos zero_lt_one,accepts]
  · cases b <;> simp [sg_mul,sg_pos h,sg_neg (neg_lt_zero.mpr (mul_self_pos.mpr h.ne')),sg_pos zero_lt_one,
      accepts,h,h.ne']

def entry (i j : ℕ) := j % 2^(i+1) < 2^i

def term (b : ℕ → Bool) (p : ℕ → ℝ[X]) (j : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | i+1 => term b p j i * (if entry i j then lower (b i) (p i) else upper (b i) (p i))

variable (b : ℕ → Bool) (p : ℕ → ℝ[X])

theorem periodic (i j : ℕ) : term b p (j+2^i) i = term b p j i := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    have he : entry i (j+2^(i+1)) = entry i j := by simp [entry]
    rw [term,term,he,pow_succ, Nat.mul_two,← Nat.add_assoc,ih,ih]

def tally (i : ℕ) (x : ℝ) := ∑ j ∈ Finset.range (2^i), sg ((term b p j i).eval x)

theorem step (i : ℕ) (x : ℝ) :
    tally b p (i+1) x = tally b p i x * weight (b i) (p i) x := by
  unfold tally
  rw [pow_succ,Nat.mul_two,Finset.sum_range_add,← Finset.sum_add_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  have h1 : entry i j := by
    unfold entry
    rw [pow_succ,Nat.mul_two,Nat.mod_eq_of_lt (by omega)]
    exact h
  have h2 : ¬entry i (2^i+j) := by
    unfold entry
    rw [pow_succ,Nat.mul_two,Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [term,ite_eq_left h1,ite_eq_right h2]
  rw [Nat.add_comm (2^i) j,periodic,eval_mul,eval_mul,sg_mul,sg_mul,weight,mul_add]

theorem detects (i : ℕ) (x : ℝ) :
    0 ≤ tally b p i x ∧ (0 < tally b p i x ↔ ∀ j < i, accepts (b j) ((p j).eval x)) := by
  induction i with
  | zero => simp [tally,term,sg_pos zero_lt_one]
  | succ i ih =>
    rw [step,Nat.forall_lt_succ_right]
    have hh := sign (b i) (p i) x
    exact ⟨mul_nonneg ih.1 hh.1,by
      rw [mul_pos_iff,ih.2,hh.2]
      simp [ih.1.not_gt]⟩

end Mask

#print axioms Mask.step
#print axioms Mask.detects
end CubicMin.Machine.QE
