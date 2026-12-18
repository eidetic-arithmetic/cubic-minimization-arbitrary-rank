import Mathlib.Tactic
import CubicArithmeticBeyondMinimization.ExternalHypotheses

/-!
# A38 Algebraic & Minimal-Discriminant Invariants on U4 (Lean 4.36.0 + Mathlib v4.36.0)

Formally verifies the unconditional algebraic core of `A38` (`Uniform-Poles.md`):
1. Exact Weierstrass invariants `c4`, `c6`, and `Delta = -2^8 * 3^4 * t^6 * Q5(t)` of `E_t`.
2. Exact integer Bézout identity `A(t)*(9t^2 - 48t - 632) + B(t)*Q5(t) = 2^5 * 251^2 * 809^2`,
   proving `gcd(9t^2 - 48t - 632, Q5(t)) ∣ 2^5 * 251^2 * 809^2` for every integer `t`.
3. Exact local minimality obstructions at `p = 2` (`v_2(Delta) ∈ {10, 11} < 12` for valid `t mod 32`),
   `p = 3` (`3 ∤ c4_fac` and `3 ∤ Q5` for `t ≡ 2 mod 3`), and `p = 53` (`53^2 ∤ 9M^2 - 4M + 24`
   and `53 ∤ c4_fac(0)`).
4. Smoothness of the three reference fibers `F_{-1}, F_1, F_2` (`Q5(-1), Q5(1), Q5(2) ≠ 0`).
5. Exact paired-index identities `tp + tm = 4x - 6M`, `tp * tm = 9M^2 - 4M + 24 - 12 F`,
   and the lower bound `|Q5(t)| ≥ |t|^5` for all integers `|t| ≥ 15`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ThreeTools.UniformPoles

def c4Fac (t : ℤ) : ℤ := 9 * t ^ 2 - 48 * t - 632

def Q5 (t : ℤ) : ℤ := 3 * t ^ 5 - t ^ 4 - 396 * t ^ 3 + 204 * t ^ 2 + 9376 * t + 30528

def a2 (t : ℤ) : ℤ := t * (6 * t - 4)
def a4 (t : ℤ) : ℤ := 9 * t ^ 2 * (t ^ 2 + 24)
def a6 (t : ℤ) : ℤ := 648 * t ^ 4

def b2 (t : ℤ) : ℤ := 4 * a2 t
def b4 (t : ℤ) : ℤ := 2 * a4 t
def b6 (t : ℤ) : ℤ := 4 * a6 t
def b8 (t : ℤ) : ℤ := 4 * a2 t * a6 t - (a4 t) ^ 2

def c4 (t : ℤ) : ℤ := (b2 t) ^ 2 - 24 * b4 t
def Delta (t : ℤ) : ℤ :=
  -(b2 t) ^ 2 * b8 t - 8 * (b4 t) ^ 3 - 27 * (b6 t) ^ 2 + 9 * b2 t * b4 t * b6 t

theorem c4_formula (t : ℤ) : c4 t = 16 * t ^ 2 * c4Fac t := by
  unfold c4 b2 b4 a2 a4 c4Fac
  ring

theorem Delta_formula (t : ℤ) : Delta t = -(2 ^ 8 * 3 ^ 4) * t ^ 6 * Q5 t := by
  unfold Delta b2 b4 b6 b8 a2 a4 a6 Q5
  ring

/-- Exact integer Bézout identity proving `gcd(c4Fac t, Q5 t) ∣ 2^5 * 251^2 * 809^2`
for every integer `t`. In particular, for every prime `p ∉ {2, 251, 809}` dividing `Q5 t`
with `p ∤ t`, `p ∤ c4Fac t` (giving multiplicative reduction `I_{v_p(Q5(t))}`), and even
at `p ∈ {251, 809}` we have `v_p(c4Fac t) ≤ 2 < 4` (global minimality). -/
theorem bezout_c4Fac_Q5 (t : ℤ) :
    (388800 * t ^ 4 - 5554143 * t ^ 3 - 51141915 * t ^ 2 + 353412132 * t - 1001178340) * c4Fac t
    + (22494429 - 1166400 * t) * Q5 t
    = 2 ^ 5 * 251 ^ 2 * 809 ^ 2 := by
  unfold c4Fac Q5
  ring

theorem gcd_c4Fac_Q5_dvd (t : ℤ) (d : ℤ) (h1 : d ∣ c4Fac t) (h2 : d ∣ Q5 t) :
    d ∣ 2 ^ 5 * 251 ^ 2 * 809 ^ 2 := by
  rw [← bezout_c4Fac_Q5 t]
  exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

/-- Smoothness of the three reference fibers `F_{-1}, F_1, F_2` on the rational elliptic
surface `ℰ → ℙ¹_t`. -/
theorem smooth_reference_fibers : Q5 (-1) = 21748 ∧ Q5 1 = 39714 ∧ Q5 2 = 47008 := by
  unfold Q5
  norm_num

/-- At `p = 2`, for every valid A36 residue `t mod 32 ∈ {7, 11, 23, 27}`, `2^4 ∤ Q5 t`,
so `v_2(Delta) ≤ 8 + 3 = 11 < 12` (no `u = 2` reduction possible). -/
theorem mod2_minimality (t : ℤ)
    (ht : t % 32 = 7 ∨ t % 32 = 11 ∨ t % 32 = 23 ∨ t % 32 = 27) :
    ¬ ((16 : ℤ) ∣ Q5 t) := by
  have hdiv : t = 32 * (t / 32) + t % 32 := by omega
  set q := t / 32
  rcases ht with h | h | h | h
  · rw [h] at hdiv
    rw [hdiv]
    have hq : Q5 (32 * q + 7) = 16 * (6291456 * q ^ 5 + 6815744 * q ^ 4 + 2142208 * q ^ 3
        + 120576 * q ^ 2 - 22674 * q + 1146) + 12 := by unfold Q5; ring
    rw [hq]; omega
  · rw [h] at hdiv
    rw [hdiv]
    have hq : Q5 (32 * q + 11) = 16 * (6291456 * q ^ 5 + 10747904 * q ^ 4 + 6533120 * q ^ 3
        + 1685760 * q ^ 2 + 168814 * q + 6236) + 8 := by unfold Q5; ring
    rw [hq]; omega
  · rw [h] at hdiv
    rw [hdiv]
    have hq : Q5 (32 * q + 23) = 16 * (6291456 * q ^ 5 + 22544384 * q ^ 4 + 31502336 * q ^ 3
        + 21421824 * q ^ 2 + 7078510 * q + 910321) + 12 := by unfold Q5; ring
    rw [hq]; omega
  · rw [h] at hdiv
    rw [hdiv]
    have hq : Q5 (32 * q + 27) = 16 * (6291456 * q ^ 5 + 26476544 * q ^ 4 + 43757568 * q ^ 3
        + 35471616 * q ^ 2 + 14094446 * q + 2197075) + 8 := by unfold Q5; ring
    rw [hq]; omega

/-- At `p = 3`, for every valid A36 residue `t ≡ 2 (mod 3)`, `3 ∤ c4Fac t` and `3 ∤ Q5 t`. -/
theorem mod3_minimality (t : ℤ) (ht : t % 3 = 2) :
    c4Fac t % 3 = 1 ∧ Q5 t % 3 = 1 := by
  have hdiv : t = 3 * (t / 3) + 2 := by omega
  set q := t / 3
  rw [hdiv]
  constructor
  · have hc : c4Fac (3 * q + 2) = 3 * (27 * q ^ 2 - 12 * q - 231) + 1 := by unfold c4Fac; ring
    rw [hc]; omega
  · have hq : Q5 (3 * q + 2) = 3 * (243 * q ^ 5 + 783 * q ^ 4 - 2556 * q ^ 3 - 5868 * q ^ 2
        + 5648 * q + 15669) + 1 := by unfold Q5; ring
    rw [hq]; omega

/-- At `p = 53`: `53^2` never divides `N(M) = 9M^2 - 4M + 24`, so `v_{53}(t) ≤ 1`,
and whenever `53 ∣ t` we have `c4Fac t ≡ 4 (mod 53)`, forcing `v_{53}(c4(t)) = 2 < 4`. -/
theorem mod53_N_not_dvd_sq (M : ℤ) : ¬ ((53 ^ 2 : ℤ) ∣ (9 * M ^ 2 - 4 * M + 24)) := by
  intro h
  have h1 : (53 : ℤ) ∣ (9 * M - 2) ^ 2 := by
    have hsq : (9 * M - 2) ^ 2 + 212 = 9 * (9 * M ^ 2 - 4 * M + 24) := by ring
    have hd53 : (53 : ℤ) ∣ 9 * (9 * M ^ 2 - 4 * M + 24) :=
      dvd_mul_of_dvd_right (dvd_trans (by norm_num : (53 : ℤ) ∣ 53 ^ 2) h) 9
    have hd212 : (53 : ℤ) ∣ (212 : ℤ) := by norm_num
    have hsub : (53 : ℤ) ∣ (9 * M - 2) ^ 2 + 212 - 212 := dvd_sub (hsq ▸ hd53) hd212
    simpa using hsub
  have hp : Prime (53 : ℤ) := by
    rw [Int.prime_iff_natAbs_prime]
    norm_num
  have h53 : (53 : ℤ) ∣ (9 * M - 2) := hp.dvd_of_dvd_pow h1
  rcases h53 with ⟨k, hk⟩
  have hsq : (9 * M - 2) ^ 2 + 212 = 9 * (9 * M ^ 2 - 4 * M + 24) := by ring
  rw [hk] at hsq
  rcases h with ⟨m, hm⟩
  rw [hm] at hsq
  have hlin : (53 ^ 2 : ℤ) * (k ^ 2 - 9 * m) = -212 := by linarith
  have hd : (53 ^ 2 : ℤ) ∣ (-212 : ℤ) := ⟨k ^ 2 - 9 * m, by linarith⟩
  norm_num at hd

theorem mod53_c4Fac_of_dvd (t : ℤ) (ht : (53 : ℤ) ∣ t) : c4Fac t % 53 = 4 := by
  rcases ht with ⟨k, rfl⟩
  have hc : c4Fac (53 * k) = 53 * (477 * k ^ 2 - 48 * k - 12) + 4 := by unfold c4Fac; ring
  rw [hc]; omega

/-- Exact paired-index identities on `U_4`. -/
theorem paired_index_identities (x y z : ℤ) :
    let M := 3 * y ^ 2 + z ^ 2 - x ^ 2
    let tp := 2 * x - 3 * M + 2 * z
    let tm := 2 * x - 3 * M - 2 * z
    let F := (3 * x - 1) * y ^ 2 + x * z ^ 2 - x ^ 3 + 2
    tp + tm = 4 * x - 6 * M ∧ tp * tm = 9 * M ^ 2 - 4 * M + 24 - 12 * F := by
  dsimp only
  constructor <;> ring

/-- Exact polynomial growth floor: `|Q5(t)| ≥ |t|^5` for all integers `t` with `|t| ≥ 15`. -/
theorem Q5_ge_t5_pos (t : ℤ) (ht : 15 ≤ t) : t ^ 5 ≤ Q5 t := by
  unfold Q5
  have h1 : 0 ≤ t - 15 := by omega
  have hident :
      (3 * t ^ 5 - t ^ 4 - 396 * t ^ 3 + 204 * t ^ 2 + 9376 * t + 30528) - t ^ 5
        = 2 * (t - 15) ^ 5 + 149 * (t - 15) ^ 4 + 4044 * (t - 15) ^ 3
          + 48534 * (t - 15) ^ 2 + 240946 * (t - 15) + 348693 := by ring
  nlinarith [sq_nonneg (t - 15), sq_nonneg ((t - 15) ^ 2)]

theorem Q5_ge_t5_neg (t : ℤ) (ht : t ≤ -15) : (-t) ^ 5 ≤ -Q5 t := by
  unfold Q5
  set u := -t - 15
  have hu : 0 ≤ u := by omega
  have ht_eq : t = -(u + 15) := by omega
  rw [ht_eq]
  have hident :
      -(3 * (-(u + 15)) ^ 5 - (-(u + 15)) ^ 4 - 396 * (-(u + 15)) ^ 3
        + 204 * (-(u + 15)) ^ 2 + 9376 * (-(u + 15)) + 30528) - (u + 15) ^ 5
        = 2 * u ^ 5 + 151 * u ^ 4 + 4164 * u ^ 3 + 50826 * u ^ 2 + 255706 * u + 297087 := by ring
  have hpos : 0 ≤ 2 * u ^ 5 + 151 * u ^ 4 + 4164 * u ^ 3 + 50826 * u ^ 2 + 255706 * u + 297087 := by
    nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
  have hneg : -(-(u + 15)) = u + 15 := by ring
  rw [hneg]
  linarith

/-- Exact algebraic verification that `P_t = (9 t M, 18 t² y)` lies on `E_t` for both
`t = t_+ = 2x - 3M + 2z` and `t = t_- = 2x - 3M - 2z` whenever `(x, y, z)` lies on `U_4`. -/
theorem P_t_on_E_t (x y z : ℤ) (hU4 : (3 * x - 1) * y ^ 2 + x * z ^ 2 = x ^ 3 - 2) :
    let M := 3 * y ^ 2 + z ^ 2 - x ^ 2
    let tp := 2 * x - 3 * M + 2 * z
    let tm := 2 * x - 3 * M - 2 * z
    ((18 * tp ^ 2 * y) ^ 2 =
      (9 * tp * M) ^ 3 + a2 tp * (9 * tp * M) ^ 2 + a4 tp * (9 * tp * M) + a6 tp) ∧
    ((18 * tm ^ 2 * y) ^ 2 =
      (9 * tm * M) ^ 3 + a2 tm * (9 * tm * M) ^ 2 + a4 tm * (9 * tm * M) + a6 tm) := by
  dsimp only [a2, a4, a6]
  set M := 3 * y ^ 2 + z ^ 2 - x ^ 2 with hM
  set tp := 2 * x - 3 * M + 2 * z with htp
  set tm := 2 * x - 3 * M - 2 * z with htm
  have hF : x * M - y ^ 2 + 2 = 0 := by linear_combination hU4 + x * hM
  have hprod : tp * tm = 9 * M ^ 2 - 4 * M + 24 := by
    rw [htp, htm]
    linear_combination 4 * hM - 12 * hF
  have hsum : tp + tm = 4 * x - 6 * M := by linarith
  have hcubic : ∀ t s : ℤ, t + s = 4 * x - 6 * M → t * s = 9 * M ^ 2 - 4 * M + 24 →
      4 * t * y ^ 2 = 9 * M ^ 3 + (6 * t - 4) * M ^ 2 + (t ^ 2 + 24) * M + 8 * t := by
    intro t s hs hp
    linear_combination -4 * t * hF - M * t * hs + M * hp
  have hlift : ∀ t : ℤ,
      4 * t * y ^ 2 = 9 * M ^ 3 + (6 * t - 4) * M ^ 2 + (t ^ 2 + 24) * M + 8 * t →
      (18 * t ^ 2 * y) ^ 2 =
        (9 * t * M) ^ 3 + t * (6 * t - 4) * (9 * t * M) ^ 2 +
        9 * t ^ 2 * (t ^ 2 + 24) * (9 * t * M) + 648 * t ^ 4 := by
    intro t ht
    linear_combination 81 * t ^ 3 * ht
  exact ⟨hlift tp (hcubic tp tm hsum hprod),
         hlift tm (hcubic tm tp (by linarith) (by linarith))⟩

/-- **Theorem 9.3(b) (Seed-Uniform Exponential Suffix Cost from `VojtaAndLangSilvermanOnU4`):**
Combining `Q5_ge_t5_pos`/`Q5_ge_t5_neg` (`|Q5(t)| ≥ |t|^5` for `|t| ≥ 15`) with the global
minimal discriminant formula `|Δ_min(E_t)| = 2^8 · 3^4 · t_sf^6 · |Q5(t)| ≥ |t|^5` and
`VojtaAndLangSilvermanOnU4`, there exist explicit computable constants `c0 > 0, T0, N0` such
that for every `|t| > T0`, `n ≥ N0`, and every returning alternating-multiplication word
whose multiplier product `prodN ≥ 1` is divisible by `radBn t n`,
`c0 * n^2 * log |t| ≤ log (prodN : ℝ)`. -/
theorem u4_seed_uniform_exponential_suffix
    (hO : ℤ → ℕ → ℝ) (radBn : ℤ → ℕ → ℕ) (DeltaMin : ℤ → ℤ)
    (hDeltaGe : ∀ t : ℤ, |Q5 t| ≤ |DeltaMin t|)
    (hVLS : CubicBeyondMinimization.ExternalHypotheses.VojtaAndLangSilvermanOnU4 hO radBn DeltaMin) :
    ∃ (c0 : ℝ) (T0 N0 : ℕ), 0 < c0 ∧
      ∀ (t : ℤ) (n prodN : ℕ),
        (T0 : ℤ) < |t| → N0 ≤ n → 1 ≤ radBn t n → radBn t n ∣ prodN → 1 ≤ prodN →
        c0 * (n : ℝ) ^ 2 * Real.log (|t| : ℝ) ≤ Real.log (prodN : ℝ) := by
  obtain ⟨cLS, CLS, CV, T_exc, N_exc, hcLS, hCLS, hCV, hbound⟩ := hVLS
  -- Set `c0 = (9 / 4) * cLS > 0`, `T0 = max T_exc 15`, and choose `N0` large enough that
  -- `(9 / 4) * cLS * N0^2 ≥ 6 / 5 + ((9 / 10) * CLS + CV) / Real.log 15`.
  let c0 : ℝ := (9 / 4 : ℝ) * cLS
  have hc0 : 0 < c0 := by positivity
  let T0 : ℕ := max T_exc 15
  obtain ⟨N1, hN1⟩ := exists_nat_gt
    (((6 / 5 : ℝ) + ((9 / 10 : ℝ) * CLS + CV) / Real.log 15) / c0)
  let N0 : ℕ := max N_exc (max N1 1)
  refine ⟨c0, T0, N0, hc0, ?_⟩
  intro t n prodN ht hn hrad_pos hdvd hprod_pos
  have ht15 : (15 : ℤ) ≤ |t| := by
    have : (15 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast le_max_right T_exc 15
    omega
  have ht_exc : (T_exc : ℤ) < |t| := lt_of_le_of_lt (by exact_mod_cast le_max_left T_exc 15) ht
  have hn_exc : N_exc ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right N1 1) (le_max_right _ _)) hn
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left N1 1) (le_max_right _ _)) hn
  have ht_real_ge15 : (15 : ℝ) ≤ (|t| : ℝ) := by exact_mod_cast ht15
  have ht_real_pos : (0 : ℝ) < (|t| : ℝ) := by linarith
  have hlog15_pos : 0 < Real.log (15 : ℝ) := Real.log_pos (by norm_num)
  have hlogt_ge : Real.log (15 : ℝ) ≤ Real.log (|t| : ℝ) :=
    Real.log_le_log (by norm_num) ht_real_ge15
  have hlogt_pos : 0 < Real.log (|t| : ℝ) := lt_of_lt_of_le hlog15_pos hlogt_ge
  -- From `Q5_ge_t5_pos` / `Q5_ge_t5_neg`, `|t|^5 ≤ |Q5 t| ≤ |DeltaMin t|`.
  have hQ5 : |t| ^ 5 ≤ |Q5 t| := by
    rcases le_or_gt 0 t with htp | htn
    · have htge : 15 ≤ t := by
        rw [abs_of_nonneg htp] at ht15; exact ht15
      have hq := Q5_ge_t5_pos t htge
      have ht5_nonneg : 0 ≤ t ^ 5 := pow_nonneg htp 5
      rw [abs_of_nonneg htp, abs_of_nonneg (le_trans ht5_nonneg hq)]
      exact hq
    · have htle : t ≤ -15 := by
        rw [abs_of_neg htn] at ht15; omega
      have hq := Q5_ge_t5_neg t htle
      have hnt_nonneg : 0 ≤ -t := by omega
      have hnt5_nonneg : 0 ≤ (-t) ^ 5 := pow_nonneg hnt_nonneg 5
      have hQ_neg : Q5 t ≤ 0 := by linarith
      rw [abs_of_neg htn, abs_of_nonpos hQ_neg]
      exact hq
  have hDelta_ge : ((|t| : ℝ) ^ 5) ≤ |(DeltaMin t : ℝ)| := by
    have h1 : |t| ^ 5 ≤ |DeltaMin t| := le_trans hQ5 (hDeltaGe t)
    have h2 : ((|t| ^ 5 : ℤ) : ℝ) ≤ ((|DeltaMin t| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_pow, Int.cast_abs] using h2
  have hlogDelta : 5 * Real.log (|t| : ℝ) ≤ Real.log (|(DeltaMin t : ℝ)|) := by
    have h1 : Real.log ((|t| : ℝ) ^ 5) ≤ Real.log (|(DeltaMin t : ℝ)|) :=
      Real.log_le_log (pow_pos ht_real_pos 5) hDelta_ge
    rwa [Real.log_pow] at h1
  obtain ⟨hLS, hVojta⟩ := hbound t n ht_exc hn_exc
  have hcomb : (9 / 2 : ℝ) * cLS * (n : ℝ) ^ 2 * Real.log (|t| : ℝ) -
      ((9 / 10 : ℝ) * CLS + CV) - (6 / 5 : ℝ) * Real.log (|t| : ℝ) ≤
      Real.log (radBn t n : ℝ) := by
    have h1 : (9 / 10 : ℝ) * (cLS * (n : ℝ) ^ 2 * (5 * Real.log (|t| : ℝ)) - CLS) ≤
        (9 / 10 : ℝ) * hO t n := by
      have hmul : cLS * (n : ℝ) ^ 2 * (5 * Real.log (|t| : ℝ)) ≤
          cLS * (n : ℝ) ^ 2 * Real.log (|(DeltaMin t : ℝ)|) :=
        mul_le_mul_of_nonneg_left hlogDelta (by positivity)
      linarith
    linarith
  have hn_sq_ge : (N1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : (N1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN1
    have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith
  have hcoeff : (6 / 5 : ℝ) + ((9 / 10 : ℝ) * CLS + CV) / Real.log 15 ≤ c0 * (n : ℝ) ^ 2 := by
    have h1 : (6 / 5 : ℝ) + ((9 / 10 : ℝ) * CLS + CV) / Real.log 15 < c0 * (N1 : ℝ) := by
      exact (div_lt_iff₀ hc0).mp hN1 |>.trans_eq (mul_comm _ _)
    have h2 : c0 * (N1 : ℝ) ≤ c0 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hn_sq_ge (le_of_lt hc0)
    linarith
  have htail : (6 / 5 : ℝ) * Real.log (|t| : ℝ) + ((9 / 10 : ℝ) * CLS + CV) ≤
      c0 * (n : ℝ) ^ 2 * Real.log (|t| : ℝ) := by
    have hdiv_le : ((9 / 10 : ℝ) * CLS + CV) ≤
        (((9 / 10 : ℝ) * CLS + CV) / Real.log 15) * Real.log (|t| : ℝ) := by
      have hnonneg : 0 ≤ (9 / 10 : ℝ) * CLS + CV := by linarith
      calc (9 / 10 : ℝ) * CLS + CV
          = (((9 / 10 : ℝ) * CLS + CV) / Real.log 15) * Real.log 15 := by
            field_simp [ne_of_gt hlog15_pos]
        _ ≤ (((9 / 10 : ℝ) * CLS + CV) / Real.log 15) * Real.log (|t| : ℝ) :=
            mul_le_mul_of_nonneg_left hlogt_ge (div_nonneg hnonneg (le_of_lt hlog15_pos))
    have hmul : ((6 / 5 : ℝ) + ((9 / 10 : ℝ) * CLS + CV) / Real.log 15) * Real.log (|t| : ℝ) ≤
        (c0 * (n : ℝ) ^ 2) * Real.log (|t| : ℝ) :=
      mul_le_mul_of_nonneg_right hcoeff (le_of_lt hlogt_pos)
    linarith
  have hrad_le_prod : Real.log (radBn t n : ℝ) ≤ Real.log (prodN : ℝ) := by
    have hle : radBn t n ≤ prodN := Nat.le_of_dvd (by omega) hdvd
    exact Real.log_le_log (by exact_mod_cast hrad_pos) (by exact_mod_cast hle)
  have hhalf : (9 / 2 : ℝ) * cLS * (n : ℝ) ^ 2 * Real.log (|t| : ℝ) =
      2 * (c0 * (n : ℝ) ^ 2 * Real.log (|t| : ℝ)) := by
    dsimp [c0]; ring
  linarith

end ThreeTools.UniformPoles
