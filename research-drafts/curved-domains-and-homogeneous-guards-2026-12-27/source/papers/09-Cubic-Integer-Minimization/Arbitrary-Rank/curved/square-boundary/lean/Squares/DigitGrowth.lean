import Squares.DigitScore

/-!
Integer estimates for the true table. We use the slightly looser exponent
2dD for every quotient, still strictly below J. No limit interchanges.
-/
namespace Squares.Digits

def Growth (e : ℕ) (f : ℤ → ℤ) : Prop :=
  ∃ C : ℤ, 0 ≤ C ∧ ∀ b : ℤ, 1 ≤ b → |f b| ≤ C*b^e

namespace Growth
variable {j k : ℕ} {f g : ℤ → ℤ}

theorem const (a : ℤ) : Growth 0 (fun _ => a) := ⟨|a|, abs_nonneg _, by simp⟩

theorem power (n : ℕ) : Growth n (fun b => b^n) :=
  ⟨1, by decide, fun b h => by rw [abs_of_nonneg (pow_nonneg (show 0 ≤ b by omega) n), one_mul]⟩

theorem mono (hf : Growth j f) (h : j ≤ k) : Growth k f := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC, fun b hb => (hf b hb).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb h) hC)⟩

theorem add (hf : Growth j f) (hg : Growth j g) :
    Growth j (fun b => f b + g b) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨A,hA,hg⟩ := hg
  refine ⟨C+A, add_nonneg hC hA, fun b hb => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf b hb) (hg b hb))

theorem sub (hf : Growth j f) (hg : Growth j g) :
    Growth j (fun b => f b - g b) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨A,hA,hg⟩ := hg
  refine ⟨C+A, add_nonneg hC hA, fun b hb => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf b hb) (hg b hb))

theorem mul (hf : Growth j f) (hg : Growth k g) :
    Growth (j+k) (fun b => f b * g b) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨A,hA,hg⟩ := hg
  refine ⟨C*A, mul_nonneg hC hA, fun b hb => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm C A]
  exact mul_le_mul (hf b hb) (hg b hb) (abs_nonneg _) ((abs_nonneg _).trans (hf b hb))

theorem left (a : ℤ) (hf : Growth j f) : Growth j (fun b => a * f b) :=
  (Growth.const a |>.mul hf).mono (by omega)

theorem right (hf : Growth j f) (a : ℤ) : Growth j (fun b => f b * a) :=
  hf.mul (Growth.const a)

theorem sum {ι : Type} [Fintype ι] (v : ι → ℤ → ℤ) (h : ∀ i, Growth j (v i)) :
    Growth j (fun b => ∑ i, v i b) := by
  suffices all : ∀ s : Finset ι, Growth j (fun b => ∑ i ∈ s, v i b) from all _
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (const 0).mono (Nat.zero_le _)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem sq (hf : Growth j f) : Growth (j+j) (fun b => (f b)^2) := by
  simp only [pow_two]
  exact hf.mul hf

theorem negative (hf : Growth j f) (a : ℤ) :
    ∃ L : ℤ, ∀ b ≥ L, f b - b^(j+1) < a := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C+|a|+1, fun b hb => ?_⟩
  have b1 : 1 ≤ b := by have := abs_nonneg a; omega
  have h := (le_abs_self _).trans (hf b b1)
  have gap : b-C ≤ (b-C)*b^j :=
    le_mul_of_one_le_right (by have := abs_nonneg a; omega) (one_le_pow₀ b1)
  rw [pow_succ]
  linarith only [gap,h,hb,neg_le_abs a]

end Growth

variable {d D : ℕ}

theorem later_growth (v : Fin d → ℤ) (i : Fin d) :
    Growth (2*(d-1)) (fun b => later b v i) := by
  apply Growth.sum (fun j b => if i < j then b^(2*(j.val-i.val-1)) * v j else 0)
  intro j
  by_cases hl : i < j
  · simp only [hl, ↓reduceIte]
    exact ((Growth.power _).right _).mono (by omega)
  · simp only [hl, ↓reduceIte]
    exact (Growth.const _).mono (by omega)

theorem quotient_growth (v : Fin d → ℤ) (i : Fin d) (k : ℕ) :
    Growth (2*d*k) (fun b => quotient (b^2) (later b v i) (v i) k) := by
  induction k with
  | zero => simp [quotient]; exact Growth.const _
  | succ k ih =>
    simp only [quotient]
    have h : Growth (2*d) (fun b => v i + b^2 * later b v i) :=
      ((Growth.const _).mono (Nat.zero_le _)).add
        (((Growth.power 2).mul (later_growth v i)).mono (by have := i.isLt; omega))
    exact ((h.mul ih).mono (by rw [Nat.mul_succ]; omega)).add
      (((later_growth v i).right _).mono (by rw [Nat.mul_succ]; omega))

namespace System
variable (P : System d D) (v : Fin d → ℤ)

theorem off_growth :
    Growth (P.J-1) (fun b => code P.J b v - b^(2*P.J)) := by
  simp only [code, add_sub_cancel_left]
  have hd := Nat.mul_le_mul_left (2*d) P.pos
  apply Growth.sum (fun j b => b^(2*j.val)*v j)
  intro j
  exact ((Growth.power _).right _).mono (by unfold J; omega)

theorem cost_growth (i : Cost d D) :
    Growth (P.J-1) (fun b => P.trueCost b v i) := by
  have := P.jpos
  cases i with
  | xi => simpa [trueCost] using ((Growth.power 1).mono (k := P.J-1) (by omega))
  | off => exact (P.off_growth v).left _
  | mon w => exact (Growth.const _).mono (Nat.zero_le _)
  | quo w =>
    have bound : w.val.count (topIndex w) ≤ D := by
      have := length_erase (topIndex w) w.val
      have := w.property.2
      omega
    have h := Nat.mul_le_mul_left (2*d) bound
    exact ((quotient_growth v (topIndex w) _).left _).mono (by unfold J; omega)
  | scaled w => exact ((Growth.power _).right _).left _

theorem score_growth :
    Growth (2*P.J-1) (fun b => P.score b v + b^(2*P.J)) := by
  have := P.jpos
  have h := Growth.sum (fun i b => P.trueCost b v i ^ 2)
    (fun i => (P.cost_growth v i).sq)
  have h' := (h.mono (k := 2*P.J-1) (by omega)).sub
    ((P.off_growth v).mono (by omega))
  convert h' using 1
  funext b
  rw [score, sub_sub_eq_add_sub]
  ring

theorem score_below (a : ℤ) : ∃ L : ℤ, ∀ b ≥ L, P.score b v < a := by
  have h := (P.score_growth v).negative a
  have := P.jpos
  simpa [show 2*P.J-1+1=2*P.J by omega] using h

end System
end Squares.Digits
