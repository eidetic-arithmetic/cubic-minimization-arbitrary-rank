import CubicQSeries

/-! Uniform polynomial operations, including convolution, differentiation and parameter-dependent choice. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
open Polynomial
variable {A B C : Zone}

namespace Series
variable {f g : A → ℝ[X]}

theorem const {u : A → ℝ} (h : Expr A u) : Series A (fun p => Polynomial.C (u p)) := by
  refine make (Reads.const 0) (fun _ => by simp) ?_
  intro B j i hi
  exact ((Says.natEq hi (Reads.const 0)).branch (h.pull j) Expr.zero).congr fun _ => by
    simp [coeff_C]

theorem zero : Series A (fun _ => 0) := (const Expr.zero).congr fun _ => map_zero _
theorem one : Series A (fun _ => 1) := (const Expr.one).congr fun _ => map_one _

theorem variableX : Series A (fun _ => X) := by
  refine make (Reads.const 1) (fun _ => by simp) ?_
  intro B j i hi
  exact ((Says.natEq (Reads.const 1) hi).branch Expr.one Expr.zero).congr fun _ => by
    simp [coeff_X,eq_comm]

theorem add (h : Series A f) (k : Series A g) : Series A (fun p => f p + g p) := by
  obtain ⟨m,hm,em⟩ := h.bound
  obtain ⟨n,hn,en⟩ := k.bound
  refine make (hm.add hn) (fun p => (natDegree_add_le ..).trans
    (max_le ((em p).trans (Nat.le_add_right ..)) ((en p).trans (Nat.le_add_left ..)))) ?_
  exact fun j _ hi =>
    (((h.pull j).coeff hi).add ((k.pull j).coeff hi)).congr fun _ => (coeff_add ..).symm

theorem sub (h : Series A f) (k : Series A g) : Series A (fun p => f p - g p) := by
  obtain ⟨m,hm,em⟩ := h.bound
  obtain ⟨n,hn,en⟩ := k.bound
  refine make (hm.add hn) (fun p => (natDegree_sub_le ..).trans
    (max_le ((em p).trans (Nat.le_add_right ..)) ((en p).trans (Nat.le_add_left ..)))) ?_
  exact fun j _ hi =>
    (((h.pull j).coeff hi).sub ((k.pull j).coeff hi)).congr fun _ => (coeff_sub ..).symm

theorem mul (h : Series A f) (k : Series A g) : Series A (fun p => f p * g p) := by
  obtain ⟨m,hm,em⟩ := h.bound
  obtain ⟨n,hn,en⟩ := k.bound
  refine make (hm.add hn) (fun p => natDegree_mul_le.trans (Nat.add_le_add (em p) (en p))) ?_
  intro B j i hi
  refine (Expr.sum (f := fun p r => (f (j p)).coeff r * (g (j p)).coeff (i p - r))
    hi.succ ?_).congr (fun p => by rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk])
  intro T l r hr _
  exact ((h.pull (j.next l)).coeff hr).mul ((k.pull (j.next l)).coeff ((l.see hi).sub hr))

theorem deriv (h : Series A f) : Series A (fun p => derivative (f p)) := by
  obtain ⟨m,hm,em⟩ := h.bound
  refine make (hm.sub (Reads.const 1)) (fun p =>
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right (em p) 1)) ?_
  exact fun j _ hi =>
    (((h.pull j).coeff hi.succ).mul ((Expr.nat hi).add Expr.one)).congr
      fun _ => (coeff_derivative ..).symm

theorem branch {P : A → Prop} [∀ p, Decidable (P p)] (hp : Says A P)
    (h : Series A f) (k : Series A g) :
    Series A (fun p => if P p then f p else g p) := by
  obtain ⟨m,hm,em⟩ := h.bound
  obtain ⟨n,hn,en⟩ := k.bound
  refine make (hm.add hn) ?_ ?_
  · intro p
    split
    · exact (em p).trans (Nat.le_add_right ..)
    · exact (en p).trans (Nat.le_add_left ..)
  intro B j i hi
  exact ((hp.pull j).branch ((h.pull j).coeff hi) ((k.pull j).coeff hi)).congr fun p =>
    by split <;> rfl
end Series

#print axioms Series.mul
#print axioms Series.branch
end CubicMin.Machine.QE
