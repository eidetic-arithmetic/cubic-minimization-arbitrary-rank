import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# Part III, Chapter 8.2: Ternary Polar-Valuation Lemma & Fiber 166 Rational Obstruction

Self-contained, unconditional Lean 4.36.0 + Mathlib v4.36.0 formalization of:
- Exact algebraic identities and unconditional integral congruences on the conic benchmark
  `U₄ : (3x - 1)y² + xz² = x³ - 2` (`x ≡ 34 [ZMOD 48]`, `y ≡ 2 [ZMOD 4]`, `3 ∣ z`, `3 ∤ y`,
  `M ≡ 1 [ZMOD 8]`, `q ≡ 22 [ZMOD 72]`) using quadratic reciprocity for `2`;
- General local polar-valuation lemma (`ternary_polar_even_val`) for any nondegenerate
  integral symmetric `3 × 3` ternary form;
- Unconditional Fiber 166 Theorem (`fiber166_no_rational_point`): `U₄` has NO rational
  triple `(x, y, z) ∈ ℚ³` with `166(3x - 1) = 9z² + 53`.

Zero `sorry`, zero `native_decide`, zero custom `axiom`s.
-/

namespace CubicBeyondMinimization.Part3.Fiber166

open Finset

/-! ============================================================================
    PILLAR 1: CONIC BENCHMARK U₄ AND FIBER 166 RATIONAL OBSTRUCTION
    ============================================================================ -/

section Pillar1_Fiber166

/-- The signed cubic conic benchmark `U₄` over `ℚ`. -/
def OnU4 (x y z : ℚ) : Prop :=
  (3 * x - 1) * y ^ 2 + x * z ^ 2 = x ^ 3 - 2

/-- The signed cubic conic benchmark `U₄` over `ℤ`. -/
def OnU4Int (x y z : ℤ) : Prop :=
  (3 * x - 1) * y ^ 2 + x * z ^ 2 = x ^ 3 - 2

/-- The companion invariant `M = 3y² + z² - x²`. -/
def M_val (x y z : ℤ) : ℤ :=
  3 * y ^ 2 + z ^ 2 - x ^ 2

/-- The companion divisor `q = 3x + 1 - 9M`. -/
def q_val (x y z : ℤ) : ℤ :=
  3 * x + 1 - 9 * M_val x y z

/-- Exact algebraic identity `x M = y² - 2` on `U₄`. -/
theorem u4_M_identity {x y z : ℤ} (h : OnU4Int x y z) :
    x * M_val x y z = y ^ 2 - 2 := by
  unfold OnU4Int at h
  unfold M_val
  linarith

/-- Exact algebraic identity `(3x - 1) q = 9z² + 53` on `U₄`. -/
theorem u4_q_identity {x y z : ℤ} (h : OnU4Int x y z) :
    (3 * x - 1) * q_val x y z = 9 * z ^ 2 + 53 := by
  unfold OnU4Int at h
  unfold q_val M_val
  linarith

private lemma u4_mod9_check :
    ∀ a b c : ZMod 9,
      (3 * a - 1) * b ^ 2 + a * c ^ 2 = a ^ 3 - 2 →
      a.val % 3 = 1 ∧ b.val % 3 ≠ 0 ∧ c.val % 3 = 0 := by
  decide

private def sqMod16 : Fin 4 → ZMod 16
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 9

private lemma u4_mod16_sq_check :
    ∀ a b c : ZMod 16,
      (3 * a - 1) * b ^ 2 + a * c ^ 2 = a ^ 3 - 2 →
      (a.val = 2 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 13) ∧
      (a.val = 2 → b.val % 4 = 2 ∧ c.val % 2 = 1) := by
  have hsq : ∀ a : ZMod 16, ∀ b c : Fin 4,
      (3 * a - 1) * sqMod16 b + a * sqMod16 c = a ^ 3 - 2 →
      (a.val = 2 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 13) ∧
      (a.val = 2 → sqMod16 b = 4 ∧ (sqMod16 c = 1 ∨ sqMod16 c = 9)) := by
    decide
  have hmem : ∀ u : ZMod 16, ∃ i : Fin 4, u ^ 2 = sqMod16 i := by
    decide
  have hb4 : ∀ u : ZMod 16, u ^ 2 = 4 → u.val % 4 = 2 := by decide
  have hc2 : ∀ u : ZMod 16, (u ^ 2 = 1 ∨ u ^ 2 = 9) → u.val % 2 = 1 := by decide
  intro a b c h
  rcases hmem b with ⟨ib, hib⟩
  rcases hmem c with ⟨ic, hic⟩
  have h' := hsq a ib ic (by simpa [hib, hic] using h)
  refine ⟨h'.1, fun ha => ?_⟩
  rcases h'.2 ha with ⟨hb, hc⟩
  exact ⟨hb4 b (hib.trans hb), hc2 c (by simpa [hic] using hc)⟩

/-- Any odd natural number whose every prime factor is `≡ 1` or `7 [MOD 8]`
is itself `≡ 1` or `7 [MOD 8]`. -/
private lemma odd_nat_mod8_of_prime_factors (n : ℕ) (hodd : n % 2 = 1)
    (hp : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 1 ∨ p % 8 = 7) :
    n % 8 = 1 ∨ n % 8 = 7 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · left; omega
    · have hne0 : n ≠ 0 := by omega
      obtain ⟨p, hpp, hpn⟩ := Nat.exists_prime_and_dvd h1
      have hp8 := hp p hpp hpn
      rcases hpn with ⟨k, rfl⟩
      have hmul2 := Nat.mul_mod p k 2
      have hk_odd : k % 2 = 1 := by
        have hp2 : p % 2 = 1 := by omega
        rw [hp2, one_mul] at hmul2
        omega
      have hk_lt : k < p * k := by
        have hp2 : 2 ≤ p := hpp.two_le
        have hk1 : 1 ≤ k := by omega
        nlinarith
      have hk8 : k % 8 = 1 ∨ k % 8 = 7 :=
        ih k hk_lt hk_odd (fun q hq hqk => hp q hq (dvd_mul_of_dvd_right hqk p))
      have hmul8 := Nat.mul_mod p k 8
      rcases hp8 with h1p | h1p <;> rcases hk8 with h1k | h1k <;>
        (rw [h1p, h1k] at hmul8; omega)

/-- Every odd prime divisor `p` of `x` on `U₄` satisfies `p ≡ ±1 [MOD 8]`. -/
theorem u4_odd_prime_div_x_mod8 {x y z : ℤ} (h : OnU4Int x y z)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpx : (p : ℤ) ∣ x) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  have hM := u4_M_identity h
  have hdvd : (p : ℤ) ∣ y ^ 2 - 2 := by
    rw [← hM]
    exact dvd_mul_of_dvd_left hpx _
  have hsq : IsSquare (2 : ZMod p) := by
    refine ⟨(y : ZMod p), ?_⟩
    have h0 : ((y ^ 2 - 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
    push_cast at h0
    linear_combination -h0
  exact (ZMod.exists_sq_eq_two_iff hp2).1 hsq

/-- **Unconditional Integral Congruences on `U₄`:**
Every integral point `(x, y, z)` on `(3x - 1)y² + xz² = x³ - 2` satisfies
`x ≡ 34 [ZMOD 48]`, `y ≡ 2 [ZMOD 4]`, `3 ∤ y`, `z ≡ 3 [ZMOD 6]`,
`M ≡ 1 [ZMOD 8]`, and `q ≡ 22 [ZMOD 72]`. -/
theorem u4_integral_congruences {x y z : ℤ} (h : OnU4Int x y z) :
    x % 48 = 34 ∧ y % 4 = 2 ∧ y % 3 ≠ 0 ∧ z % 2 = 1 ∧ z % 3 = 0 ∧
    M_val x y z % 8 = 1 ∧ q_val x y z % 72 = 22 := by
  have h9 : (3 * (x : ZMod 9) - 1) * (y : ZMod 9) ^ 2 + (x : ZMod 9) * (z : ZMod 9) ^ 2 =
      (x : ZMod 9) ^ 3 - 2 := by
    have := congrArg (Int.cast (R := ZMod 9)) h
    simpa using this
  have hmod9 := u4_mod9_check (x : ZMod 9) (y : ZMod 9) (z : ZMod 9) h9
  have hx9 : ((x : ZMod 9).val : ℤ) = x % 9 := ZMod.val_intCast x
  have hy9 : ((y : ZMod 9).val : ℤ) = y % 9 := ZMod.val_intCast y
  have hz9 : ((z : ZMod 9).val : ℤ) = z % 9 := ZMod.val_intCast z
  have hx3 : x % 3 = 1 := by omega
  have hy3 : y % 3 ≠ 0 := by omega
  have hz3 : z % 3 = 0 := by omega
  have h16 : (3 * (x : ZMod 16) - 1) * (y : ZMod 16) ^ 2 + (x : ZMod 16) * (z : ZMod 16) ^ 2 =
      (x : ZMod 16) ^ 3 - 2 := by
    have := congrArg (Int.cast (R := ZMod 16)) h
    simpa using this
  have hmod16 := u4_mod16_sq_check (x : ZMod 16) (y : ZMod 16) (z : ZMod 16) h16
  have hx16_eq : ((x : ZMod 16).val : ℤ) = x % 16 := ZMod.val_intCast x
  have hy16_eq : ((y : ZMod 16).val : ℤ) = y % 16 := ZMod.val_intCast y
  have hz16_eq : ((z : ZMod 16).val : ℤ) = z % 16 := ZMod.val_intCast z
  have hx16_cases : x % 16 = 2 ∨ x % 16 = 5 ∨ x % 16 = 6 ∨ x % 16 = 13 := by omega
  -- Rule out x % 16 ∈ {5, 13} and x % 16 = 6 using quadratic reciprocity for 2.
  have hx16 : x % 16 = 2 := by
    rcases hx16_cases with h2 | h5 | h6 | h13
    · exact h2
    · exfalso
      have hodd : x.natAbs % 2 = 1 := by omega
      have hnat8 : x.natAbs % 8 = 1 ∨ x.natAbs % 8 = 7 :=
        odd_nat_mod8_of_prime_factors x.natAbs hodd (fun p hp hpd => by
          have hp2 : p ≠ 2 := by
            intro hp2; subst hp2; omega
          exact u4_odd_prime_div_x_mod8 h hp hp2 (Int.natCast_dvd.2 hpd))
      omega
    · exfalso
      have heven : 2 ∣ x.natAbs := by omega
      set k := x.natAbs / 2
      have hxk : x.natAbs = 2 * k := by omega
      have hk_odd : k % 2 = 1 := by omega
      have hk8 : k % 8 = 1 ∨ k % 8 = 7 :=
        odd_nat_mod8_of_prime_factors k hk_odd (fun p hp hpd => by
          have hp2 : p ≠ 2 := by intro hp2; subst hp2; omega
          have hpx : p ∣ x.natAbs := by rw [hxk]; exact dvd_mul_of_dvd_right hpd 2
          exact u4_odd_prime_div_x_mod8 h hp hp2 (Int.natCast_dvd.2 hpx))
      omega
    · exfalso
      have hodd : x.natAbs % 2 = 1 := by omega
      have hnat8 : x.natAbs % 8 = 1 ∨ x.natAbs % 8 = 7 :=
        odd_nat_mod8_of_prime_factors x.natAbs hodd (fun p hp hpd => by
          have hp2 : p ≠ 2 := by intro hp2; subst hp2; omega
          exact u4_odd_prime_div_x_mod8 h hp hp2 (Int.natCast_dvd.2 hpd))
      omega
  have hyz16 := hmod16.2 (by omega)
  have hy4 : y % 4 = 2 := by omega
  have hz2 : z % 2 = 1 := by omega
  have hx48 : x % 48 = 34 := by omega
  have hM8 : M_val x y z % 8 = 1 := by
    unfold M_val
    have hy8 : y ^ 2 % 8 = 4 := by
      have hmul := Int.mul_emod y y 8
      have hsq : y ^ 2 = y * y := sq y
      rw [hsq, hmul]
      have : y % 8 = 2 ∨ y % 8 = 6 := by omega
      rcases this with h0 | h0 <;> rw [h0] <;> norm_num
    have hz8 : z ^ 2 % 8 = 1 := by
      have hmul := Int.mul_emod z z 8
      have hsq : z ^ 2 = z * z := sq z
      rw [hsq, hmul]
      have : z % 8 = 1 ∨ z % 8 = 3 ∨ z % 8 = 5 ∨ z % 8 = 7 := by omega
      rcases this with h0 | h0 | h0 | h0 <;> rw [h0] <;> norm_num
    have hx8 : x ^ 2 % 8 = 4 := by
      have hmul := Int.mul_emod x x 8
      have hsq : x ^ 2 = x * x := sq x
      rw [hsq, hmul]
      have : x % 8 = 2 := by omega
      rw [this]; norm_num
    omega
  have hq72 : q_val x y z % 72 = 22 := by
    unfold q_val
    omega
  exact ⟨hx48, hy4, hy3, hz2, hz3, hM8, hq72⟩

/-! ### General Reusable Ternary Polar-Valuation Lemma -/

/-- Determinant of a `3 × 3` matrix represented as `Fin 3 → Fin 3 → ℤ`. -/
def det3 (A : Fin 3 → Fin 3 → ℤ) : ℤ :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
  A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
  A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

/-- Symmetric bilinear pairing `Pᵀ B Q` for `3 × 3` integral matrix `B`. -/
def bilin3 (B : Fin 3 → Fin 3 → ℤ) (P Q : Fin 3 → ℤ) : ℤ :=
  ∑ i : Fin 3, ∑ j : Fin 3, P i * B i j * Q j

/-- Quadratic form `Pᵀ B P`. -/
def quad3 (B : Fin 3 → Fin 3 → ℤ) (P : Fin 3 → ℤ) : ℤ :=
  bilin3 B P P

/-- `det(Mᵀ B M) = (det M)² * det B` for `3 × 3` matrices over `ℤ` (pure polynomial identity). -/
private lemma det3_gram (B : Fin 3 → Fin 3 → ℤ) (u v w : Fin 3 → ℤ) :
    let cols : Fin 3 → Fin 3 → ℤ := ![u, v, w]
    det3 (fun i j => bilin3 B (cols i) (cols j)) =
      (det3 (fun i j => cols j i)) ^ 2 * det3 B := by
  simp only [det3, bilin3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  ring

/-- If a `3 × 3` matrix has its top-left `2 × 2` block divisible by `p`, then `p ∣ det3`. -/
private lemma dvd_det3_of_top_left_zero {p : ℤ} {A : Fin 3 → Fin 3 → ℤ}
    (h00 : p ∣ A 0 0) (h01 : p ∣ A 0 1) (h10 : p ∣ A 1 0) (h11 : p ∣ A 1 1) :
    p ∣ det3 A := by
  rcases h00 with ⟨c00, hc00⟩
  rcases h01 with ⟨c01, hc01⟩
  rcases h10 with ⟨c10, hc10⟩
  rcases h11 with ⟨c11, hc11⟩
  unfold det3
  rw [hc00, hc01, hc10, hc11]
  refine ⟨c00 * (p * c11 * A 2 2 - A 1 2 * A 2 1) -
    c01 * (p * c10 * A 2 2 - A 1 2 * A 2 0) +
    A 0 2 * (c10 * A 2 1 - c11 * A 2 0), ?_⟩
  ring

/-- In `𝔽_p³` with `p ∤ det B`, two vectors `Q, R` with `Q_i ≢ 0`, `R_i = 0`, `R_j ≢ 0`
cannot span a totally isotropic plane mod `p`. -/
private lemma not_isotropic_pair_mod_p {B : Fin 3 → Fin 3 → ℤ} {p : ℕ} (hp : p.Prime)
    (hdet : ¬ (p : ℤ) ∣ det3 B) {Q R : Fin 3 → ℤ}
    {i j : Fin 3} (hij : i ≠ j)
    (hQi : ¬ (p : ℤ) ∣ Q i) (hRi : R i = 0) (hRj : ¬ (p : ℤ) ∣ R j)
    (hQQ : (p : ℤ) ∣ bilin3 B Q Q) (hQR : (p : ℤ) ∣ bilin3 B Q R)
    (hRQ : (p : ℤ) ∣ bilin3 B R Q) (hRR : (p : ℤ) ∣ bilin3 B R R) : False := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  -- Pick the third standard basis vector e_k for k ∉ {i, j}.
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> simp_all
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  let ek : Fin 3 → ℤ := fun m => if m = k then 1 else 0
  let cols : Fin 3 → Fin 3 → ℤ := ![Q, R, ek]
  have hgram := det3_gram B Q R ek
  have hdvd_gram : (p : ℤ) ∣ det3 (fun a b => bilin3 B (cols a) (cols b)) :=
    dvd_det3_of_top_left_zero hQQ hQR hRQ hRR
  rw [hgram] at hdvd_gram
  -- Compute det(cols) = ± Q_i * R_j
  have hdet_cols : det3 (fun a b => cols b a) = Q i * R j ∨
      det3 (fun a b => cols b a) = -(Q i * R j) := by
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals try exact absurd rfl hij
    all_goals try exact absurd rfl hki
    all_goals try exact absurd rfl hkj
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hRi
    all_goals simp only [cols, ek, det3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ↓reduceIte, Fin.reduceEq, hRi]
    all_goals first | (left; ring1) | (right; ring1)
  have hndvd_M : ¬ (p : ℤ) ∣ det3 (fun a b => cols b a) := by
    rcases hdet_cols with hM | hM <;> rw [hM]
    · intro hd
      rcases hpZ.dvd_or_dvd hd with h1 | h2
      · exact hQi h1
      · exact hRj h2
    · intro hd
      have hd' : (p : ℤ) ∣ Q i * R j := dvd_neg.1 hd
      rcases hpZ.dvd_or_dvd hd' with h1 | h2
      · exact hQi h1
      · exact hRj h2
  rcases hpZ.dvd_or_dvd hdvd_gram with hM2 | hB
  · exact hndvd_M (hpZ.dvd_of_dvd_pow hM2)
  · exact hdet hB

/-- **Reusable Local Polar-Valuation Lemma (Fiber 166 §2):**
Let `B` be an integral symmetric `3 × 3` matrix with `det B ≠ 0`, and let `P, Q ∈ ℤ³`
be primitive isotropic vectors (`Pᵀ B P = Qᵀ B Q = 0`) with nonzero pairing `Pᵀ B Q ≠ 0`.
Then for every odd prime `p ∤ det B`, the `p`-adic valuation `v_p(Pᵀ B Q)` is even. -/
theorem ternary_polar_even_val {B : Fin 3 → Fin 3 → ℤ}
    (hBsym : ∀ i j, B i j = B j i)
    {P Q : Fin 3 → ℤ}
    (hPprim : ∀ p : ℕ, p.Prime → ∃ i, ¬ (p : ℤ) ∣ P i)
    (hQprim : ∀ p : ℕ, p.Prime → ∃ i, ¬ (p : ℤ) ∣ Q i)
    (hPiso : quad3 B P = 0) (hQiso : quad3 B Q = 0)
    (hne : bilin3 B P Q ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hdet : ¬ (p : ℤ) ∣ det3 B) :
    Even ((bilin3 B P Q).natAbs.factorization p) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  by_cases hpL : (p : ℤ) ∣ bilin3 B P Q
  · obtain ⟨i, hQi⟩ := hQprim p hp
    -- Form R' = Q_i * P - P_i * Q.
    let R' : Fin 3 → ℤ := fun m => Q i * P m - P i * Q m
    have hR'i : R' i = 0 := by simp [R']; ring
    have hsym_bilin : ∀ X Y : Fin 3 → ℤ, bilin3 B X Y = bilin3 B Y X := by
      intro X Y
      simp only [bilin3, Fin.sum_univ_three]
      have h01 := hBsym 0 1; have h02 := hBsym 0 2; have h12 := hBsym 1 2
      linear_combination (X 0 * Y 1 - X 1 * Y 0) * h01 +
        (X 0 * Y 2 - X 2 * Y 0) * h02 + (X 1 * Y 2 - X 2 * Y 1) * h12
    have hR'Q : bilin3 B R' Q = Q i * bilin3 B P Q := by
      simp only [bilin3, R', Fin.sum_univ_three]
      have hQ0 : quad3 B Q = 0 := hQiso
      simp only [quad3, bilin3, Fin.sum_univ_three] at hQ0
      linear_combination -P i * hQ0
    have hR'R' : bilin3 B R' R' = -2 * Q i * P i * bilin3 B P Q := by
      simp only [bilin3, R', Fin.sum_univ_three]
      have hP0 : quad3 B P = 0 := hPiso
      have hQ0 : quad3 B Q = 0 := hQiso
      simp only [quad3, bilin3, Fin.sum_univ_three] at hP0 hQ0
      have h01 := hBsym 0 1; have h02 := hBsym 0 2; have h12 := hBsym 1 2
      rw [h01, h02, h12] at hP0 hQ0 ⊢
      linear_combination Q i ^ 2 * hP0 + P i ^ 2 * hQ0
    -- Step 1: p divides every coordinate of R'.
    have hpR' : ∀ m : Fin 3, (p : ℤ) ∣ R' m := by
      intro m
      by_contra hm
      have hmi : m ≠ i := by intro h; subst h; exact hm (by rw [hR'i]; exact dvd_zero _)
      have hQQ : (p : ℤ) ∣ bilin3 B Q Q := by rw [← quad3, hQiso]; exact dvd_zero _
      have hQR' : (p : ℤ) ∣ bilin3 B Q R' := by
        rw [hsym_bilin, hR'Q]; exact dvd_mul_of_dvd_right hpL _
      have hR'Q_dvd : (p : ℤ) ∣ bilin3 B R' Q := by
        rw [hR'Q]; exact dvd_mul_of_dvd_right hpL _
      have hR'R'_dvd : (p : ℤ) ∣ bilin3 B R' R' := by
        rw [hR'R']; exact dvd_mul_of_dvd_right hpL _
      exact not_isotropic_pair_mod_p hp hdet hmi.symm hQi hR'i hm hQQ hQR' hR'Q_dvd hR'R'_dvd
    -- Step 2: p does not divide P i (by primitivity of P).
    have hPi : ¬ (p : ℤ) ∣ P i := by
      intro hPi_dvd
      obtain ⟨m, hPm⟩ := hPprim p hp
      have hm : (p : ℤ) ∣ Q i * P m := by
        have h1 := hpR' m
        have h2 : Q i * P m = R' m + P i * Q m := by simp [R']
        rw [h2]
        exact dvd_add h1 (dvd_mul_of_dvd_left hPi_dvd _)
      rcases hpZ.dvd_or_dvd hm with hQ_d | hP_d
      · exact hQi hQ_d
      · exact hPm hP_d
    -- Step 3: Extract the maximal p-power e ≥ 1 dividing all coordinates of R'.
    have hR'_ne : ∃ m : Fin 3, R' m ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : bilin3 B R' Q = 0 := by
        simp only [bilin3, Fin.sum_univ_three, hall 0, hall 1, hall 2]
        ring
      rw [hR'Q] at h0
      have hQi_ne : Q i ≠ 0 := fun h => hQi (by rw [h]; exact dvd_zero _)
      exact hne (by rcases mul_eq_zero.1 h0 with h1 | h2; exact absurd h1 hQi_ne; exact h2)
    let g : ℕ := Nat.gcd (R' 0).natAbs (Nat.gcd (R' 1).natAbs (R' 2).natAbs)
    have hg_ne : g ≠ 0 := by
      rcases hR'_ne with ⟨m, hm⟩
      intro hg0
      have h0 : (R' 0).natAbs = 0 := (Nat.gcd_eq_zero_iff.1 hg0).1
      have h12 : Nat.gcd (R' 1).natAbs (R' 2).natAbs = 0 := (Nat.gcd_eq_zero_iff.1 hg0).2
      have h1 : (R' 1).natAbs = 0 := (Nat.gcd_eq_zero_iff.1 h12).1
      have h2 : (R' 2).natAbs = 0 := (Nat.gcd_eq_zero_iff.1 h12).2
      fin_cases m <;> exact hm (Int.natAbs_eq_zero.1 (by assumption))
    let e : ℕ := g.factorization p
    have hpg : p ∣ g := by
      have hd0 : p ∣ (R' 0).natAbs := Int.natCast_dvd.1 (hpR' 0)
      have hd1 : p ∣ (R' 1).natAbs := Int.natCast_dvd.1 (hpR' 1)
      have hd2 : p ∣ (R' 2).natAbs := Int.natCast_dvd.1 (hpR' 2)
      exact Nat.dvd_gcd hd0 (Nat.dvd_gcd hd1 hd2)
    have he_pos : 1 ≤ e :=
      Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1
        (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.2 ⟨hp, hpg, hg_ne⟩))
    have hpe_dvd_g : p ^ e ∣ g := Nat.ordProj_dvd g p
    have hpe_dvd_R' : ∀ m : Fin 3, ((p ^ e : ℕ) : ℤ) ∣ R' m := by
      intro m
      have hgm : g ∣ (R' m).natAbs := by
        fin_cases m
        · exact Nat.gcd_dvd_left _ _
        · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      exact Int.natCast_dvd.2 (dvd_trans hpe_dvd_g hgm)
    let R : Fin 3 → ℤ := fun m => R' m / ((p ^ e : ℕ) : ℤ)
    have hR'_eq : ∀ m : Fin 3, R' m = ((p ^ e : ℕ) : ℤ) * R m := fun m =>
      (Int.mul_ediv_cancel' (hpe_dvd_R' m)).symm
    have hRi : R i = 0 := by simp [R, hR'i]
    have hR_prim : ∃ j : Fin 3, ¬ (p : ℤ) ∣ R j := by
      by_contra hall
      push Not at hall
      have hpe1 : p ^ (e + 1) ∣ g := by
        have hdm : ∀ m : Fin 3, p ^ (e + 1) ∣ (R' m).natAbs := fun m => by
          have hm1 : ((p ^ e : ℕ) : ℤ) * (p : ℤ) ∣ R' m := by
            rw [hR'_eq m]; exact mul_dvd_mul_left _ (hall m)
          have hm2 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ R' m := by
            simpa [pow_succ, Nat.cast_mul] using hm1
          exact Int.natCast_dvd.1 hm2
        exact Nat.dvd_gcd (hdm 0) (Nat.dvd_gcd (hdm 1) (hdm 2))
      have hle : e + 1 ≤ g.factorization p :=
        (hp.pow_dvd_iff_le_factorization hg_ne).1 hpe1
      omega
    -- Step 4: Scale identities by p^e and p^{2e}.
    have hR'Q_scale : bilin3 B R' Q = (p : ℤ) ^ e * bilin3 B R Q := by
      simp only [bilin3, Fin.sum_univ_three, hR'_eq 0, hR'_eq 1, hR'_eq 2, Nat.cast_pow]
      ring
    have hR'R'_scale : bilin3 B R' R' = (p : ℤ) ^ (2 * e) * bilin3 B R R := by
      simp only [bilin3, Fin.sum_univ_three, hR'_eq 0, hR'_eq 1, hR'_eq 2, Nat.cast_pow,
        pow_mul, sq]
      ring
    have hkey : (p : ℤ) ^ (2 * e) * bilin3 B R R = -2 * Q i * P i * bilin3 B P Q := by
      rw [← hR'R'_scale, hR'R']
    have hndvd_coeff : ¬ (p : ℤ) ∣ (-2 * Q i * P i) := by
      intro hd
      have hp2Z : ¬ (p : ℤ) ∣ (2 : ℤ) := by
        intro h2
        have h2n : p ∣ 2 := Int.natCast_dvd.1 h2
        have := Nat.le_of_dvd (by norm_num) h2n
        have := hp.two_le
        omega
      have hd1 : (p : ℤ) ∣ 2 * Q i * P i := by
        have : -2 * Q i * P i = -(2 * Q i * P i) := by ring
        rw [this] at hd; exact dvd_neg.1 hd
      rcases hpZ.dvd_or_dvd hd1 with h2Q | hP
      · rcases hpZ.dvd_or_dvd h2Q with h2 | hQ
        · exact hp2Z h2
        · exact hQi hQ
      · exact hPi hP
    -- Step 5: Show p^{2e} ∣ bilin3 B P Q, hence p ∣ bilin3 B R Q, hence p ∤ bilin3 B R R.
    have hp2e_dvd_L : (p : ℤ) ^ (2 * e) ∣ bilin3 B P Q := by
      have hcop : IsCoprime ((p : ℤ) ^ (2 * e)) (-2 * Q i * P i) := by
        refine IsCoprime.pow_left ?_
        exact (hpZ.coprime_iff_not_dvd).2 hndvd_coeff
      have hdvd_prod : (p : ℤ) ^ (2 * e) ∣ (-2 * Q i * P i) * bilin3 B P Q :=
        ⟨bilin3 B R R, hkey.symm⟩
      exact hcop.dvd_of_dvd_mul_left hdvd_prod
    have hp_dvd_RQ : (p : ℤ) ∣ bilin3 B R Q := by
      rcases hp2e_dvd_L with ⟨c, hc⟩
      have h1 : (p : ℤ) ^ e * bilin3 B R Q = (p : ℤ) ^ e * ((p : ℤ) ^ e * (Q i * c)) := by
        rw [← hR'Q_scale, hR'Q, hc]
        have : (p : ℤ) ^ (2 * e) = (p : ℤ) ^ e * (p : ℤ) ^ e := by
          rw [← pow_add, two_mul]
        rw [this]; ring
      have hpe_ne : (p : ℤ) ^ e ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.2 hp.ne_zero)
      have h2 : bilin3 B R Q = (p : ℤ) ^ e * (Q i * c) := mul_left_cancel₀ hpe_ne h1
      rw [h2]
      have hpe1 : (p : ℤ) ∣ (p : ℤ) ^ e := dvd_pow_self _ (by omega)
      exact dvd_mul_of_dvd_left hpe1 _
    have hp_ndvd_RR : ¬ (p : ℤ) ∣ bilin3 B R R := by
      intro hRR
      obtain ⟨j, hRj⟩ := hR_prim
      have hji : j ≠ i := by intro h; subst h; exact hRj (by rw [hRi]; exact dvd_zero _)
      have hQQ : (p : ℤ) ∣ bilin3 B Q Q := by rw [← quad3, hQiso]; exact dvd_zero _
      have hQR : (p : ℤ) ∣ bilin3 B Q R := by rw [hsym_bilin]; exact hp_dvd_RQ
      exact not_isotropic_pair_mod_p hp hdet hji.symm hQi hRi hRj hQQ hQR hp_dvd_RQ hRR
    -- Step 6: Deduce factorization p (bilin3 B P Q).natAbs = 2 * e.
    have hval_eq : (bilin3 B P Q).natAbs.factorization p = 2 * e := by
      have hle1 : 2 * e ≤ (bilin3 B P Q).natAbs.factorization p := by
        refine (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.2 hne)).1 ?_
        have : ((p ^ (2 * e) : ℕ) : ℤ) ∣ bilin3 B P Q := by simpa [Nat.cast_pow] using hp2e_dvd_L
        exact Int.natCast_dvd.1 this
      have hlt : ¬ 2 * e + 1 ≤ (bilin3 B P Q).natAbs.factorization p := by
        intro hge
        have hdvd1 : p ^ (2 * e + 1) ∣ (bilin3 B P Q).natAbs :=
          (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.2 hne)).2 hge
        have hdvd1Z : (p : ℤ) ^ (2 * e + 1) ∣ bilin3 B P Q := by
          simpa [Nat.cast_pow] using Int.natCast_dvd.2 hdvd1
        rcases hdvd1Z with ⟨k, hk⟩
        have h2 : (p : ℤ) ^ (2 * e) * bilin3 B R R =
            (p : ℤ) ^ (2 * e) * ((p : ℤ) * (-2 * Q i * P i * k)) := by
          rw [hkey, hk, pow_succ]; ring
        have hpe_ne : (p : ℤ) ^ (2 * e) ≠ 0 :=
          pow_ne_zero (2 * e) (Nat.cast_ne_zero.2 hp.ne_zero)
        have h3 : bilin3 B R R = (p : ℤ) * (-2 * Q i * P i * k) :=
          mul_left_cancel₀ hpe_ne h2
        exact hp_ndvd_RR ⟨-2 * Q i * P i * k, h3⟩
      omega
    rw [hval_eq]
    exact ⟨e, by omega⟩
  · -- p ∤ bilin3 B P Q, so valuation is 0 (even).
    have h0 : (bilin3 B P Q).natAbs.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd => hpL (Int.natCast_dvd.2 hd))
    rw [h0]
    exact ⟨0, rfl⟩

/-! ### Unconditional Rational Obstruction at Fiber `q = 166` -/

/-- The ternary quadratic form matrix for fiber `q = 166`. -/
def B166 : Fin 3 → Fin 3 → ℤ :=
  ![![3, -4492, 0], ![-4492, -165275, 0], ![0, 0, -1]]

/-- Primitive base isotropic point `Q = (3102, 1, 913)` on the fiber-166 conic. -/
def Q166 : Fin 3 → ℤ := ![3102, 1, 913]

/-- Polar tangent linear form `L = 4814 U - 14099459 V - 913 w`. -/
def L166 (U V w : ℤ) : ℤ := 4814 * U - 14099459 * V - 913 * w

/-- Conjugate polar tangent form `L' = 4814 U - 14099459 V + 913 w`. -/
def L166' (U V w : ℤ) : ℤ := 4814 * U - 14099459 * V + 913 * w

theorem B166_det : det3 B166 = 83 ^ 2 * 3001 := by
  decide

theorem Q166_isotropic : quad3 B166 Q166 = 0 := by
  decide

theorem L166_eq_bilin (U V w : ℤ) : bilin3 B166 ![U, V, w] Q166 = L166 U V w := by
  simp only [bilin3, B166, Q166, L166, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Exact polar-tangent factorization `L * L' = 83² * 3001 * (U - 3102 V)²` on the fiber-166 conic. -/
theorem L166_tangent_identity {U V w : ℤ}
    (hconic : w ^ 2 = 3 * U ^ 2 - 8984 * U * V - 165275 * V ^ 2) :
    L166 U V w * L166' U V w = 83 ^ 2 * 3001 * (U - 3102 * V) ^ 2 := by
  unfold L166 L166'
  linear_combination -913 ^ 2 * hconic

private lemma fiber166_mod8_check :
    ∀ m n w : ZMod 8,
      (m.val % 2 = 1 ∨ n.val % 2 = 1) →
      w ^ 2 = 3 * m ^ 4 - 8984 * m ^ 2 * n ^ 2 - 165275 * n ^ 4 →
      m.val % 2 = 1 ∧ n.val % 2 = 1 ∧ w.val % 4 = 0 ∧
      (4814 * m ^ 2 - 14099459 * n ^ 2 - 913 * w).val % 4 = 3 := by
  decide

private lemma fiber166_mod5_check :
    ∀ m n w : ZMod 5,
      (m ≠ 0 ∨ n ≠ 0) →
      w ^ 2 = 3 * m ^ 4 - 8984 * m ^ 2 * n ^ 2 - 165275 * n ^ 4 →
      let l := 4814 * m ^ 2 - 14099459 * n ^ 2 - 913 * w
      l = 1 ∨ l = 4 := by
  decide

/-- If a positive natural number `N` has even `p`-adic valuation at every prime outside
`{83, 3001}`, then `N = 83^a * 3001^b * s²` with `a, b ∈ {0, 1}`. -/
private lemma nat_decomp_83_3001 (N : ℕ) (hN : 0 < N)
    (heven : ∀ p : ℕ, p.Prime → p ≠ 83 → p ≠ 3001 → Even (N.factorization p)) :
    ∃ a b s : ℕ, a < 2 ∧ b < 2 ∧ N = 83 ^ a * 3001 ^ b * s ^ 2 := by
  have h83 : Nat.Prime 83 := by norm_num
  have h3001 : Nat.Prime 3001 := by norm_num
  let a := N.factorization 83 % 2
  let b := N.factorization 3001 % 2
  let s := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / 2)
  refine ⟨a, b, s, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), ?_⟩
  have hprod : N = ∏ p ∈ N.primeFactors, p ^ (N.factorization p) :=
    Nat.prod_primeFactors_pow_factorization hN.ne'
  have hs2 : s ^ 2 = ∏ p ∈ N.primeFactors, p ^ (2 * (N.factorization p / 2)) := by
    simp only [s, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  have hsplit : ∀ p ∈ N.primeFactors,
      p ^ (N.factorization p) =
        p ^ (N.factorization p % 2) * p ^ (2 * (N.factorization p / 2)) := fun p _ => by
    rw [← pow_add]
    congr 1
    omega
  rw [hprod, hs2]
  have hprod2 : (∏ p ∈ N.primeFactors, p ^ (N.factorization p)) =
      (∏ p ∈ N.primeFactors, p ^ (N.factorization p % 2)) *
      (∏ p ∈ N.primeFactors, p ^ (2 * (N.factorization p / 2))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hsplit
  rw [hprod2]
  congr 1
  -- Only p ∈ {83, 3001} can have odd exponent in N.primeFactors.
  have hrem : (∏ p ∈ N.primeFactors, p ^ (N.factorization p % 2)) =
      (∏ p ∈ ({83, 3001} : Finset ℕ), p ^ (N.factorization p % 2)) := by
    have hsub1 : (∏ p ∈ N.primeFactors ∩ {83, 3001}, p ^ (N.factorization p % 2)) =
        ∏ p ∈ N.primeFactors, p ^ (N.factorization p % 2) := by
      refine Finset.prod_subset Finset.inter_subset_left fun p hp hnot => ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp83 : p ≠ 83 := fun h => hnot (Finset.mem_inter.2 ⟨hp, by simp [h]⟩)
      have hp3001 : p ≠ 3001 := fun h => hnot (Finset.mem_inter.2 ⟨hp, by simp [h]⟩)
      rcases heven p hp_prime hp83 hp3001 with ⟨k, hk⟩
      have : N.factorization p % 2 = 0 := by omega
      simp [this]
    have hsub2 : (∏ p ∈ N.primeFactors ∩ {83, 3001}, p ^ (N.factorization p % 2)) =
        ∏ p ∈ ({83, 3001} : Finset ℕ), p ^ (N.factorization p % 2) := by
      refine Finset.prod_subset Finset.inter_subset_right fun p hp hnot => ?_
      have hnotp : p ∉ N.primeFactors := fun h => hnot (Finset.mem_inter.2 ⟨h, hp⟩)
      have h0 : N.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hnotp
      simp [h0]
    exact hsub1.symm.trans hsub2
  rw [hrem, Finset.prod_pair (by norm_num : (83 : ℕ) ≠ 3001)]

private lemma fiber166_final_contra {L a b s : ℕ} (ha : a < 2) (hb : b < 2)
    (hL : L = 83 ^ a * 3001 ^ b * s ^ 2)
    (hLN : L % 4 = 3) (hLN5 : L % 5 = 1 ∨ L % 5 = 4) : False := by
  have hs_mod4 : s ^ 2 % 4 = 0 ∨ s ^ 2 % 4 = 1 := by
    have hmul := Nat.mul_mod s s 4
    have hsq : s ^ 2 = s * s := sq s
    rw [hsq, hmul]
    have hm : s % 4 < 4 := Nat.mod_lt s (by norm_num)
    interval_cases s % 4 <;> norm_num
  have hs_mod5 : s ^ 2 % 5 = 0 ∨ s ^ 2 % 5 = 1 ∨ s ^ 2 % 5 = 4 := by
    have hmul := Nat.mul_mod s s 5
    have hsq : s ^ 2 = s * s := sq s
    rw [hsq, hmul]
    have hm : s % 5 < 5 := Nat.mod_lt s (by norm_num)
    interval_cases s % 5 <;> norm_num
  rw [hL] at hLN hLN5
  interval_cases a <;> interval_cases b
  · simp only [pow_zero, one_mul] at hLN; omega
  · simp only [pow_zero, pow_one, one_mul] at hLN
    have hmul : (3001 * s ^ 2) % 4 = (1 * (s ^ 2 % 4)) % 4 := by
      calc (3001 * s ^ 2) % 4 = (3001 % 4 * (s ^ 2 % 4)) % 4 := Nat.mul_mod _ _ 4
        _ = (1 * (s ^ 2 % 4)) % 4 := by norm_num
    rw [hmul] at hLN
    rcases hs_mod4 with h0 | h0 <;> rw [h0] at hLN <;> omega
  · simp only [pow_zero, pow_one, mul_one] at hLN5
    have hmul : (83 * s ^ 2) % 5 = (3 * (s ^ 2 % 5)) % 5 := by
      calc (83 * s ^ 2) % 5 = (83 % 5 * (s ^ 2 % 5)) % 5 := Nat.mul_mod _ _ 5
        _ = (3 * (s ^ 2 % 5)) % 5 := by norm_num
    rw [hmul] at hLN5
    rcases hs_mod5 with h0 | h0 | h0 <;> rw [h0] at hLN5 <;> omega
  · simp only [pow_one] at hLN5
    have hmul : (83 * 3001 * s ^ 2) % 5 = (3 * (s ^ 2 % 5)) % 5 := by
      calc (83 * 3001 * s ^ 2) % 5 = ((83 * 3001) % 5 * (s ^ 2 % 5)) % 5 := Nat.mul_mod _ _ 5
        _ = (3 * (s ^ 2 % 5)) % 5 := by
            have : (83 * 3001) % 5 = 3 := by norm_num
            rw [this]
    rw [hmul] at hLN5
    rcases hs_mod5 with h0 | h0 | h0 <;> rw [h0] at hLN5 <;> omega

/-- **Theorem (Unconditional Fiber 166 Rational Obstruction):**
The signed cubic surface `U₄ : (3x - 1)y² + xz² = x³ - 2` has NO rational point
`(x, y, z) ∈ ℚ³` satisfying `166(3x - 1) = 9z² + 53`. -/
theorem fiber166_no_rational_point (x y z : ℚ)
    (hu4 : OnU4 x y z) (hf : 166 * (3 * x - 1) = 9 * z ^ 2 + 53) : False := by
  -- Step 1: Eliminate x and derive (166 y)² = 3 z⁴ - 8984 z² - 165275.
  have hx : x = (9 * z ^ 2 + 219) / 498 := by linarith
  have h3x1 : 3 * x - 1 = (9 * z ^ 2 + 53) / 166 := by linarith
  have h3x1_ne : 3 * x - 1 ≠ 0 := by
    rw [h3x1]
    have : (0 : ℚ) < 9 * z ^ 2 + 53 := by positivity
    linarith
  have hquartic : (166 * y) ^ 2 = 3 * z ^ 4 - 8984 * z ^ 2 - 165275 := by
    have h1 : (3 * x - 1) * ((166 * y) ^ 2 - (3 * z ^ 4 - 8984 * z ^ 2 - 165275)) = 0 := by
      unfold OnU4 at hu4
      rw [hx] at hu4 ⊢
      linear_combination 166 ^ 2 * hu4
    rcases mul_eq_zero.1 h1 with hzero | hq
    · exact absurd hzero h3x1_ne
    · linarith
  -- Step 2: Clear denominators with z = m / n in lowest terms, n > 0.
  let m : ℤ := z.num
  let n : ℤ := (z.den : ℤ)
  have hn_pos : (0 : ℤ) < n := Int.natCast_pos.2 z.pos
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hz_eq : z = (m : ℚ) / (n : ℚ) := (Rat.num_div_den z).symm
  have hcop : Nat.Coprime m.natAbs z.den := z.reduced
  -- Show w = 166 * y * n² is an integer because its square is an integer.
  let wQ : ℚ := 166 * y * (n : ℚ) ^ 2
  have hwQ_sq : wQ ^ 2 = ((3 * m ^ 4 - 8984 * m ^ 2 * n ^ 2 - 165275 * n ^ 4 : ℤ) : ℚ) := by
    have h2 : wQ ^ 2 = (166 * y) ^ 2 * (n : ℚ) ^ 4 := by ring
    rw [h2, hquartic, hz_eq]
    push_cast
    field_simp [hn_ne]
  have hw_den : wQ.den = 1 := by
    have hwd_pos : (0 : ℚ) < (wQ.den : ℚ) := Nat.cast_pos.2 wQ.pos
    have hnum_eq : ((wQ.num ^ 2 : ℤ) : ℚ) =
        (((3 * m ^ 4 - 8984 * m ^ 2 * n ^ 2 - 165275 * n ^ 4) * (wQ.den : ℤ) ^ 2 : ℤ) : ℚ) := by
      have hw_split : wQ = (wQ.num : ℚ) / (wQ.den : ℚ) := (Rat.num_div_den wQ).symm
      rw [hw_split, div_pow] at hwQ_sq
      have h1 := (div_eq_iff (pow_ne_zero 2 hwd_pos.ne')).1 hwQ_sq
      push_cast at h1 ⊢
      exact h1
    have hZ : wQ.num ^ 2 =
        (3 * m ^ 4 - 8984 * m ^ 2 * n ^ 2 - 165275 * n ^ 4) * (wQ.den : ℤ) ^ 2 := by
      exact_mod_cast hnum_eq
    have hdvd_sq : wQ.den ∣ wQ.num.natAbs ^ 2 := by
      have h1 : (wQ.den : ℤ) ∣ wQ.num ^ 2 :=
        ⟨(3 * m ^ 4 - 8984 * m ^ 2 * n ^ 2 - 165275 * n ^ 4) * (wQ.den : ℤ), by
          rw [hZ]; ring⟩
      simpa [Int.natAbs_pow] using Int.natCast_dvd.1 h1
    have hcop_sq : Nat.Coprime (wQ.num.natAbs ^ 2) wQ.den := wQ.reduced.pow_left 2
    exact Nat.eq_one_of_dvd_one (by rw [← hcop_sq.gcd_eq_one]; exact Nat.dvd_gcd hdvd_sq dvd_rfl)
  let w : ℤ := wQ.num
  have hw_eq : wQ = (w : ℚ) := by
    have := (Rat.num_div_den wQ).symm
    rw [hw_den] at this
    simpa [w] using this
  have hconic : w ^ 2 = 3 * (m ^ 2) ^ 2 - 8984 * m ^ 2 * n ^ 2 - 165275 * (n ^ 2) ^ 2 := by
    have hq : ((w ^ 2 : ℤ) : ℚ) =
        ((3 * (m ^ 2) ^ 2 - 8984 * m ^ 2 * n ^ 2 - 165275 * (n ^ 2) ^ 2 : ℤ) : ℚ) := by
      have h1 : ((w ^ 2 : ℤ) : ℚ) = wQ ^ 2 := by rw [hw_eq]; push_cast; rfl
      rw [h1, hwQ_sq]
      push_cast; ring
    exact_mod_cast hq
  -- Step 3: Set U = m², V = n², P = (U, V, w), L = L166 U V w.
  let U : ℤ := m ^ 2
  let V : ℤ := n ^ 2
  have hV_pos : 0 < V := by positivity
  have hU_nonneg : 0 ≤ U := by positivity
  have hUV_ne : U ≠ 3102 * V := by
    intro hEq
    -- Since gcd(m, n) = 1, n² ∣ m² implies n = 1, so m² = 3102, impossible (55² < 3102 < 56²).
    have hcop2 : Nat.Coprime (m ^ 2).natAbs (n ^ 2).natAbs := by
      have h1 : (m ^ 2).natAbs = m.natAbs ^ 2 := Int.natAbs_pow m 2
      have h2 : (n ^ 2).natAbs = z.den ^ 2 := by
        simp [n, Int.natAbs_pow]
      rw [h1, h2]
      exact hcop.pow 2 2
    have hdvd : (n ^ 2).natAbs ∣ (m ^ 2).natAbs := by
      have hEqN : (m ^ 2).natAbs = 3102 * (n ^ 2).natAbs := by
        have := congrArg Int.natAbs hEq
        simpa [U, V, Int.natAbs_mul] using this
      exact ⟨3102, by linarith⟩
    have hn1 : (n ^ 2).natAbs = 1 :=
      Nat.eq_one_of_dvd_one (by rw [← hcop2.gcd_eq_one]; exact Nat.dvd_gcd hdvd dvd_rfl)
    have hV1 : V = 1 := by omega
    have hU3102 : m ^ 2 = 3102 := by linarith
    have hm_abs : m.natAbs * m.natAbs = 3102 := by
      have := congrArg Int.natAbs hU3102
      simpa [sq, Int.natAbs_mul] using this
    have hlt56 : m.natAbs < 56 := by nlinarith
    have hgt55 : 55 < m.natAbs := by
      by_contra hle
      push Not at hle
      have := Nat.mul_le_mul hle hle
      omega
    omega
  have hLL' : L166 U V w * L166' U V w = 83 ^ 2 * 3001 * (U - 3102 * V) ^ 2 :=
    L166_tangent_identity hconic
  have hLL'_pos : 0 < L166 U V w * L166' U V w := by
    rw [hLL']
    have hsq : 0 < (U - 3102 * V) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hUV_ne)
    nlinarith
  have hL_sum_pos : 0 < L166 U V w + L166' U V w := by
    have hw2 : 0 ≤ 3 * U ^ 2 - 8984 * U * V - 165275 * V ^ 2 := by
      rw [← hconic]; positivity
    have hU_gt : 2994 * V < U := by nlinarith
    unfold L166 L166'
    nlinarith
  have hL_pos : 0 < L166 U V w := by nlinarith
  -- Step 4: Apply ternary_polar_even_val to P = ![U, V, w] and Q = Q166.
  have hPprim : ∀ p : ℕ, p.Prime → ∃ i : Fin 3, ¬ (p : ℤ) ∣ (![U, V, w] : Fin 3 → ℤ) i := by
    intro p hp
    by_cases hU : (p : ℤ) ∣ U
    · refine ⟨1, fun hV => ?_⟩
      have hpU : p ∣ m.natAbs := hp.dvd_of_dvd_pow (by simpa [U, Int.natAbs_pow] using Int.natCast_dvd.1 hU)
      have hpV : p ∣ z.den := hp.dvd_of_dvd_pow (by simpa [V, n, Int.natAbs_pow] using Int.natCast_dvd.1 hV)
      have := Nat.dvd_gcd hpU hpV
      rw [hcop.gcd_eq_one] at this
      exact hp.not_dvd_one this
    · exact ⟨0, hU⟩
  have hQprim : ∀ p : ℕ, p.Prime → ∃ i : Fin 3, ¬ (p : ℤ) ∣ Q166 i := fun p hp =>
    ⟨1, by simpa [Q166] using (fun h => hp.not_dvd_one (Int.natCast_dvd.1 h))⟩
  have hPiso : quad3 B166 ![U, V, w] = 0 := by
    simp only [quad3, bilin3, B166, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith [hconic]
  have hBsym : ∀ i j, B166 i j = B166 j i := by decide
  have heven_odd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 83 → p ≠ 3001 →
      Even ((L166 U V w).natAbs.factorization p) := by
    intro p hp hp2 hp83 hp3001
    have hdet : ¬ (p : ℤ) ∣ det3 B166 := by
      rw [B166_det]
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
      intro hd
      rcases hpZ.dvd_or_dvd hd with h83 | h3001
      · have h1 : p ∣ 83 := hp.dvd_of_dvd_pow (Int.natCast_dvd.1 h83)
        have h2 : p = 83 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h1
        exact hp83 h2
      · have h1 : p ∣ 3001 := Int.natCast_dvd.1 h3001
        have h2 : p = 3001 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h1
        exact hp3001 h2
    have h := ternary_polar_even_val hBsym hPprim hQprim hPiso Q166_isotropic
      (by rw [L166_eq_bilin]; exact hL_pos.ne') hp hp2 hdet
    rwa [L166_eq_bilin] at h
  -- Step 5: Mod 8 check gives L ≡ 3 [ZMOD 4] (so L is odd, v_2(L) = 0).
  have hcop2 : (m : ZMod 8).val % 2 = 1 ∨ (n : ZMod 8).val % 2 = 1 := by
    have hm8 : ((m : ZMod 8).val : ℤ) = m % 8 := ZMod.val_intCast m
    have hn8 : ((n : ZMod 8).val : ℤ) = n % 8 := ZMod.val_intCast n
    by_contra hboth
    push Not at hboth
    have h2m : 2 ∣ m.natAbs := by omega
    have h2n : 2 ∣ z.den := by omega
    have := Nat.dvd_gcd h2m h2n
    rw [hcop.gcd_eq_one] at this
    omega
  have hconic8 : (w : ZMod 8) ^ 2 =
      3 * (m : ZMod 8) ^ 4 - 8984 * (m : ZMod 8) ^ 2 * (n : ZMod 8) ^ 2 -
      165275 * (n : ZMod 8) ^ 4 := by
    have h' : w ^ 2 = 3 * m ^ 4 - 8984 * m ^ 2 * n ^ 2 - 165275 * n ^ 4 := by
      linear_combination hconic
    have := congrArg (Int.cast (R := ZMod 8)) h'
    simpa using this
  have hmod8 := fiber166_mod8_check (m : ZMod 8) (n : ZMod 8) (w : ZMod 8) hcop2 hconic8
  have hLmod4 : L166 U V w % 4 = 3 := by
    have hL8 : ((L166 U V w : ZMod 8).val : ℤ) = L166 U V w % 8 := ZMod.val_intCast _
    have hL8_eq : (L166 U V w : ZMod 8) =
        4814 * (m : ZMod 8) ^ 2 - 14099459 * (n : ZMod 8) ^ 2 - 913 * (w : ZMod 8) := by
      simp [L166, U, V]
    rw [hL8_eq] at hL8
    omega
  -- Step 6: Mod 5 check gives L % 5 ∈ {1, 4}.
  have hcop5 : (m : ZMod 5) ≠ 0 ∨ (n : ZMod 5) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h5m : 5 ∣ m.natAbs :=
      Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd m 5).1 hboth.1)
    have h5n : 5 ∣ z.den :=
      Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd n 5).1 hboth.2)
    have := Nat.dvd_gcd h5m h5n
    rw [hcop.gcd_eq_one] at this
    omega
  have hconic5 : (w : ZMod 5) ^ 2 =
      3 * (m : ZMod 5) ^ 4 - 8984 * (m : ZMod 5) ^ 2 * (n : ZMod 5) ^ 2 -
      165275 * (n : ZMod 5) ^ 4 := by
    have h' : w ^ 2 = 3 * m ^ 4 - 8984 * m ^ 2 * n ^ 2 - 165275 * n ^ 4 := by
      linear_combination hconic
    have := congrArg (Int.cast (R := ZMod 5)) h'
    simpa using this
  have hmod5 := fiber166_mod5_check (m : ZMod 5) (n : ZMod 5) (w : ZMod 5) hcop5 hconic5
  have hLmod5 : L166 U V w % 5 = 1 ∨ L166 U V w % 5 = 4 := by
    have hL5 : ((L166 U V w : ZMod 5).val : ℤ) = L166 U V w % 5 := ZMod.val_intCast _
    have hL5_eq : (L166 U V w : ZMod 5) =
        4814 * (m : ZMod 5) ^ 2 - 14099459 * (n : ZMod 5) ^ 2 - 913 * (w : ZMod 5) := by
      simp [L166, U, V]
    rw [hL5_eq] at hL5
    rcases hmod5 with h0 | h0
    · rw [h0] at hL5
      have hv1 : (1 : ZMod 5).val = 1 := by decide
      rw [hv1] at hL5; left; omega
    · rw [h0] at hL5
      have hv4 : (4 : ZMod 5).val = 4 := by decide
      rw [hv4] at hL5; right; omega
  -- Step 7: Combine prime support {83, 3001}, L % 4 = 3, and L % 5 ∈ {1, 4} for contradiction.
  have heven_all : ∀ p : ℕ, p.Prime → p ≠ 83 → p ≠ 3001 →
      Even ((L166 U V w).natAbs.factorization p) := by
    intro p hp hp83 hp3001
    by_cases hp2 : p = 2
    · subst hp2
      have hodd : ¬ 2 ∣ (L166 U V w).natAbs := by omega
      rw [Nat.factorization_eq_zero_of_not_dvd hodd]
      exact ⟨0, rfl⟩
    · exact heven_odd p hp hp2 hp83 hp3001
  obtain ⟨a, b, s, ha, hb, hdecomp⟩ :=
    nat_decomp_83_3001 (L166 U V w).natAbs (Int.natAbs_pos.2 hL_pos.ne') heven_all
  have hLN : (L166 U V w).natAbs % 4 = 3 := by omega
  have hLN5 : (L166 U V w).natAbs % 5 = 1 ∨ (L166 U V w).natAbs % 5 = 4 := by omega
  exact fiber166_final_contra ha hb hdecomp hLN hLN5

end Pillar1_Fiber166

end CubicBeyondMinimization.Part3.Fiber166
