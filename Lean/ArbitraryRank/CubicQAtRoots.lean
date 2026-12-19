import CubicQMasks
import CubicQQuery

/-! Uniform testing at real roots with a varying number of sign constraints. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
open Polynomial
open RealQE (AtRoot accepts sg zeros)
variable {A B C : Zone}

def meet (b : ℕ → Bool) (u : ℕ → ℝ[X]) (n : ℕ) (x : ℝ) :=
  ∀ i < n, accepts (b i) ((u i).eval x)

structure Family (A : Zone) (b : A → ℕ → Bool) (u : A → ℕ → ℝ[X]) (n : A → ℕ) : Prop where
  length : Seen A n
  sign : ∀ {B : Zone} (j : Wire B A) (i : B → ℕ), Seen B i → (∀ p, i p < n (j p)) →
    Seen B fun p => b (j p) (i p)
  poly : ∀ {B : Zone} (j : Wire B A) (i : B → ℕ), Seen B i → (∀ p, i p < n (j p)) →
    Series B fun p => u (j p) (i p)

namespace Family
variable {b : A → ℕ → Bool} {u : A → ℕ → ℝ[X]} {n : A → ℕ}

theorem pull (h : Family A b u n) (j : Wire B A) :
    Family B (fun p => b (j p)) (fun p => u (j p)) (fun p => n (j p)) :=
  ⟨j.see h.length,fun k => h.sign (j.next k),fun k => h.poly (j.next k)⟩

theorem terms (h : Family A b u n) {r : A → ℕ} (hr : Seen A r) :
    Series A (fun p => Mask.term (b p) (u p) (r p) (n p)) := by
  refine Series.iterate (r := fun p => Mask.term (b p) (u p) (r p)) h.length Series.one ?_
  intro B j i hi he ht
  have ss := Says.known (h.sign j i hi he)
  have sp := h.poly j i hi he
  have hp := sp.mul sp
  have st : Says B (fun p => Mask.entry (i p) (r (j p))) := by
    have two : Seen B (fun _ => 2) := Reads.const _
    exact (Says.natLe ((j.see hr).rem (two.pow hi.succ)).succ (two.pow hi)).congr
      fun _ => Iff.rfl
  have a := Series.branch ss sp Series.one
  have c := Series.branch ss hp (((Series.zero.sub Series.one).mul sp).mul sp)
  exact (ht.mul (Series.branch st a c)).congr fun p => by
    rw [Mask.term,Mask.lower,Mask.upper,zero_sub]

theorem test (h : Family A b u n) {f : A → ℝ[X]} (k : Series A f) :
    Says A (fun p => AtRoot (f p) (meet (b p) (u p) (n p))) := by
  have hsum := Expr.sum (f := fun p j =>
    ∑ x ∈ zeros (f p), sg ((Mask.term (b p) (u p) j (n p)).eval x))
    ((Reads.const 2).pow h.length) (fun j _ hi _ => (k.pull j).query ((h.pull j).terms hi))
  refine hsum.pos.congr fun p => ?_
  rw [Finset.sum_comm]
  change (0 < ∑ x ∈ zeros (f p), Mask.tally (b p) (u p) (n p) x) ↔ _
  rw [Finset.sum_pos_iff_of_nonneg (fun x _ => (Mask.detects _ _ _ x).1)]
  unfold AtRoot meet
  exact exists_congr fun x => and_congr_right fun _ => (Mask.detects _ _ _ x).2
end Family

#print axioms Family.terms
#print axioms Family.test
end CubicMin.Machine.QE
