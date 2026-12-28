import Squares.Midpoint

/-!
Global questions must include every exceptional fibre. Apply the
parameter theorem to the constant specialization and use strict midpoint
convexity to distinguish coercivity from a constant integral line.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Set
variable {I : Type} [Fintype I] {H : Matrix I I ℤ[X]} {b : I → ℤ[X]} {d : ℤ}

def Falls (f : (I → ℤ) → ℤ) :=
  ∃ v : I → ℤ, ∀ m : ℤ, ∀ᶠ t : ℤ in atTop, f (t • v) < m

def ConstantLine (f : (I → ℤ) → ℤ) :=
  ∃ v : I → ℤ, v ≠ 0 ∧ ∀ t : ℤ, f (t • v) = 0

theorem fixed (hs : ∀ i j, H i j = H j i) (b : I → ℤ[X]) (hd : 0 < d) (x : ℤ) :
    Falls (cost H b d x) ∨ ∃ z, ∀ w, cost H b d x z ≤ cost H b d x w := by
  let A : Matrix I I ℤ[X] := Matrix.of fun i j => C (eval x (H i j))
  let l := fun i => C (eval x (b i))
  have h (i j) : A i j = A j i := by simp only [A,Matrix.of_apply,hs i j]
  have e (y : ℤ) : cost A l d y = cost H b d x := by
    funext z
    simp only [cost,A,l,Matrix.of_apply,eval_C]
  rcases parameter (b := l) h hd with ⟨v,hv⟩|⟨P,_,hw⟩
  · obtain ⟨y,hy⟩ := hv.exists
    rw [e] at hy
    exact Or.inl ⟨evalVec y v,hy⟩
  · obtain ⟨y,F,hy⟩ := hw.exists
    obtain ⟨z,hz,_⟩ := hy y le_rfl (by simp)
    rw [optimal_iff A l hd,e] at hz
    exact Or.inr ⟨z,hz⟩

theorem midpoint_cost (hs : ∀ i j, H i j = H j i) (b : I → ℤ[X]) (d x : ℤ)
    (z v : I → ℤ) : cost H b d x (z+v) + cost H b d x (z-v) =
      2*cost H b d x z + 2*d*eval x (pair H (embed v) (embed v)) := by
  have h (r u : I → ℤ[X]) : pen H b d (r+u) + pen H b d (r+(-1:ℤ[X]) • u) =
      2*pen H b d r + 2*C d*pair H u u := by
    unfold pen
    rw [expand hs,expand hs,plin_add,plin_add,plin_scale,pair_square,
      pair_comm hs r ((-1 : ℤ[X]) • u),pair_scale,pair_comm hs u r]
    ring
  have h1 : embed z + embed v = embed (z+v) := by funext i; simp [embed]
  have h2 : embed z + (-1 : ℤ[X]) • embed v = embed (z-v) := by
    funext i
    simp [embed,sub_eq_add_neg]
  have e := h (embed z) (embed v)
  rw [h1,h2] at e
  simpa only [eval_add,eval_mul,eval_ofNat,eval_C,eval_pen,eval_embed] using congrArg (eval x) e

theorem cost_multiple (H : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d x t : ℤ) (v : I → ℤ) :
    cost H b d x (t • v) = d * eval x (pair H (embed v) (embed v)) * t^2 +
      2 * eval x (plin b (embed v)) * t := by
  simpa only [embed,eval_C,Pi.smul_def,smul_eq_mul] using line_cost H b d x t (embed v)

theorem direction {x : ℤ} (hd : 0 < d) (v : I → ℤ)
    (h : eval x (pair H (embed v) (embed v)) ≤ 0)
    (hf : ¬Falls (cost H b d x)) : ∀ t : ℤ, cost H b d x (t • v) = 0 := by
  let q := d * eval x (pair H (embed v) (embed v))
  let a := 2 * eval x (plin b (embed v))
  have hq : q = 0 := by
    rcases (mul_nonpos_of_nonneg_of_nonpos hd.le h).lt_or_eq with lt|eq
    · exact False.elim (hf ⟨v,fun m => by
        simpa only [cost_multiple] using line_small q a m (Or.inl lt)⟩)
    exact eq
  have ha : a = 0 := by
    rcases lt_trichotomy a 0 with lt|eq|gt
    · exact False.elim (hf ⟨v,fun m => by
        simpa only [cost_multiple] using line_small q a m (Or.inr ⟨hq,lt⟩)⟩)
    · exact eq
    · apply False.elim
      apply hf
      refine ⟨-v,fun m => ?_⟩
      filter_upwards [line_small q (-a) m (Or.inr ⟨hq,neg_neg_of_pos gt⟩)] with t ht
      rw [smul_neg,← neg_smul,cost_multiple]
      change q * (-t)^2 + a * -t < m
      linarith only [ht]
  intro t
  rw [cost_multiple]
  change q*t^2 + a*t = 0
  rw [hq,ha]
  ring

theorem fixed_finite {x : ℤ} (hs : ∀ i j, H i j = H j i) (hd : 0 < d)
    (hf : ¬Falls (cost H b d x)) (hc : ¬ConstantLine (cost H b d x)) :
    ∀ m, {z | cost H b d x z ≤ m}.Finite := by
  obtain ⟨z,hz⟩ := (fixed hs b hd x).resolve_left hf
  refine StrictMidpoint.finite ?_ ⟨_,hz⟩
  intro w v hv
  have h : 0 < eval x (pair H (embed v) (embed v)) := by
    by_contra! e
    exact hc ⟨v,hv,direction hd v e hf⟩
  rw [midpoint_cost hs]
  exact lt_add_of_pos_right _ (by positivity)

end Squares.One
