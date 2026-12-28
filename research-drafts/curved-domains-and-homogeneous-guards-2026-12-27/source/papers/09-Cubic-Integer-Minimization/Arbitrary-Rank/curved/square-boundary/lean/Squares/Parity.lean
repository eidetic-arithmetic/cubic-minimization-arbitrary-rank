import Squares.DigitImages
import Mathlib.Algebra.Polynomial.Div

/-! The parity obstruction holds even on the negative ray, and only
the free coordinates are required to preserve congruences. -/
namespace Squares.Digits

def Preserves (f : ℤ → ℤ) := ∀ x y, x < 0 → y < 0 → x-y ∣ f x-f y

theorem polynomial_preserves (p : Polynomial ℤ) : Preserves (fun y => p.eval y) :=
  fun a b _ _ => Polynomial.sub_dvd_eval_sub a b p

theorem Preserves.rigid {f : ℤ → ℤ} (cp : Preserves f)
    (small : ∃ K, ∀ y < 0, |f y| ≤ K) : f (-1) = f (-3) := by
  obtain ⟨K,hK⟩ := small
  have ha := abs_le.mp (hK (-1) (by decide))
  have hb := abs_le.mp (hK (-3) (by decide))
  let m := -2*K-10
  have neg : m < 0 := by dsimp [m]; omega
  have hc := abs_le.mp (hK m neg)
  have a := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (cp (-1) m (by decide) neg)
    (by dsimp [m] at *; omega)
  have b := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (cp (-3) m (by decide) neg)
    (by dsimp [m] at *; omega)
  omega

theorem four_sq {x y : ℤ} (h : 2 ∣ x-y) : 4 ∣ x^2-y^2 := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k*(y+k), ?_⟩
  rw [show x = y+2*k by omega]
  ring

theorem four_pow {x y : ℤ} (h : 2 ∣ x-y) (k : ℕ) : 4 ∣ x^(2*k)-y^(2*k) := by
  rw [pow_mul, pow_mul]
  exact (four_sq h).trans (sub_dvd_pow_sub_pow _ _ _)

theorem four_code {x y : ℤ} (h : 2 ∣ x-y) (J : ℕ) {d : ℕ} (a : Fin d → ℤ) :
    4 ∣ code J x a - code J y a := by
  rw [code, code, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine dvd_add (four_pow h J) (Finset.dvd_sum ?_)
  intro i _
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (four_pow h _) _

namespace System

variable {d D : ℕ} {P : System d D} {n : ℤ}

theorem four_value {z y : P.Pt ℤ} (hm : 4 ∣ z.M-y.M)
    (he : ∀ i, 2 ∣ z.f i-y.f i) : 4 ∣ cubic n z - cubic n y := by
  rw [cubic, cubic, sub_sub_sub_comm, add_sub_add_comm, add_sub_add_comm]
  refine dvd_sub (dvd_add (dvd_add ?_ ?_) ?_) hm
  · rw [← mul_sub]
    exact dvd_mul_of_dvd_left (by decide) _
  · rw [penalty, penalty, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    apply four_sq
    cases i with
    | xi => exact he _
    | mon w => exact he _
    | quo w => exact he _
    | off => rw [cost, cost, ← mul_sub]; exact dvd_mul_right _ _
    | scaled w =>
      rw [cost, cost, ← mul_sub]
      exact dvd_mul_of_dvd_left (by decide) _
  · rw [padCost, padCost, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun i _ => four_sq (he (.inr i)))

theorem no_congruence_section (fin : {v | P.Solves n v}.Finite) (bd : Bool)
    (g : ℤ → P.Pt ℤ) (cp : ∀ i, Preserves (fun y => (g y).f i)) :
    ¬ (∀ y < 0, g y ∈ P.fibre n bd y) := by
  intro all
  have decoded (y : ℤ) (hy : y < 0) :
      P.Solves n (answer (g y).f) ∧
        (g y).M = code P.J (base (g y).f) (answer (g y).f) := by
    obtain ⟨hz,h⟩ := all y hy
    have low := lower n hz.2.1
    exact decode hz (by omega) (by omega)
  have eq : answer (g (-1)).f = answer (g (-3)).f := by
    funext i
    obtain ⟨K,hK⟩ := (fin.image (fun v => |v i|)).bddAbove
    have t : Preserves (fun y => answer (g y).f i) :=
      cp (.inl (P.cell 0 0 (start D [i]),0))
    exact t.rigid ⟨K, fun y hy => hK ⟨_,(decoded y hy).1,rfl⟩⟩
  have he (i) : 2 ∣ (g (-1)).f i - (g (-3)).f i := cp i (-1) (-3) (by decide) (by decide)
  have hm : 4 ∣ (g (-1)).M - (g (-3)).M := by
    rw [(decoded (-1) (by decide)).2, (decoded (-3) (by decide)).2, eq]
    exact four_code (he (.inl (P.cell 1 0 .one,0))) _ _
  have hf := four_value (n := n) hm he
  rw [(all (-1) (by decide)).2, (all (-3) (by decide)).2] at hf
  exact (by decide : ¬ (4 : ℤ) ∣ -1 - -3) hf

theorem no_polynomial_section (fin : {v | P.Solves n v}.Finite) (bd : Bool)
    (g : ℤ → P.Pt ℤ) (poly : ∀ i, ∃ p : Polynomial ℤ, ∀ y, (g y).f i = p.eval y) :
    ¬ (∀ y, g y ∈ P.fibre n bd y) := by
  intro all
  refine no_congruence_section fin bd g (fun i => ?_) (fun y _ => all y)
  obtain ⟨p,hp⟩ := poly i
  intro x y hx hy
  simp only [hp]
  exact polynomial_preserves p x y hx hy

end System

theorem even_adjust (z : ℤ) : 2 ∣ z^2-z := by
  obtain ⟨k,h | h⟩ : ∃ k : ℤ, z = 2*k ∨ z = 2*k+1 := ⟨z / 2, by omega⟩
  · exact ⟨2*k^2-k, by rw [h]; ring⟩
  · exact ⟨2*k^2+k, by rw [h]; ring⟩

/-- Arithmetic conclusion once two integral first columns satisfy the norm identity. -/
theorem first_column_difference {H K t u : ℤ} (h : 2*H = t^2) (k : 2*K = u^2)
    (same : 4 ∣ H-K) : 4 ∣ t-u := by
  have ht := even_adjust t
  have hu := even_adjust u
  obtain ⟨a,rfl⟩ : 2 ∣ t := by omega
  obtain ⟨b,rfl⟩ : 2 ∣ u := by omega
  have e : H = 2*a^2 := by linarith only [h]
  have f : K = 2*b^2 := by linarith only [k]
  have := even_adjust a
  have := even_adjust b
  omega

theorem trace_parity {ι κ : Type} [Fintype ι] [Fintype κ]
    (h g : ι → ℤ) (v w : κ → ℤ) {t u A B : ℤ}
    (col : 2 * ∑ i, h i ^ 2 = t^2) (col' : 2 * ∑ i, g i ^ 2 = u^2)
    (ph : ∀ i, 2 ∣ h i - g i) (pv : ∀ i, 2 ∣ v i - w i) (rest : 4 ∣ A-B) :
    4 ∣ (A + (∑ i, v i ^ 2) - t) - (B + (∑ i, w i ^ 2) - u) := by
  have norm : 4 ∣ (∑ i, h i ^ 2) - ∑ i, g i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun i _ => four_sq (ph i))
  rw [sub_sub_sub_comm, add_sub_add_comm, ← Finset.sum_sub_distrib]
  exact dvd_sub (dvd_add rest (Finset.dvd_sum (fun i _ => four_sq (pv i))))
    (first_column_difference col col' norm)

end Squares.Digits
