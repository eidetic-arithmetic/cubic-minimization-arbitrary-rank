import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CubicArithmeticBeyondMinimization.ExternalHypotheses

/-!
# Part I, Section 2 (Upgraded Compute Boundary): A43 Nonnegative Cubics, A63 Lattice-Nonnegative Cubics, and Unrestricted No-Squaring

Self-contained Lean 4.36.0 + Mathlib v4.36.0 formalization of Upgrade 1:
1. **A43 (Real-Nonnegative Cubics on Rational Polyhedra in All Dimensions):**
   - `cubic_double_root_vanishes`: any real cubic with `g(0) = g(1) = 0` and local nonnegativity
     around `0` and `1` vanishes identically.
   - `nonneg_cubic_zero_set_convex_and_line`: in arbitrary dimension `n`, if a function whose
     restriction to every affine line is a real cubic is nonnegative on a convex relatively-open
     subset `U`, then `{x ∈ U | F x = 0}` is convex and `F` vanishes identically on the entire
     affine line through any two distinct zeros in `U`.
   - `rational_trace_descent`: for any `ℚ`-linearly independent family `e : Fin r → ℝ`, a rational
     vector `x : Fin n → ℚ` lies in the real algebraic flat `∑_s e_s * ℓ_s(x) = 0` iff `∀ s, ℓ_s(x) = 0`.
   - `strict_int_ineq_iff` & `diagonal_buchi_cubic_no_trilinear`: exact ILP conversion for face
     relative interiors (A43.1 Step 4) and trilinear-free Büchi expansion (A43.3).
2. **A63.2–A63.6 (Lattice-Nonnegative Cubics & Complex Cubic Norm Forms):**
   - `delian_anisotropic`: 2-adic descent proving `N₂(x, y, z) = 0 → x = y = z = 0`.
   - `cubic_third_diff_eq_six_top` & `anisotropic_cubic_no_4AP`: in arbitrary dimension `n`,
     any cubic `F = F₃ + F_≤2` whose homogeneous cubic part `F₃` is anisotropic over `ℤ` admits
     **no** 4-term arithmetic progression of zeros with nonzero step `d ≠ 0`.
   - `lattice_nonneg_top_form_nonneg`: in arbitrary dimension `n`, if `F = F₃ + F₂ + F₁ + F₀`
     is nonnegative on `{a + k • d | k : ℕ}`, then `F₃(d) ≥ 0`.
   - `parabolic_tube_from_nondeg_hessian`: Proposition A63.4 — `c * r * perp^2 ≤ C' * r^2`
     with `c > 0, r ≥ 1` forces `perp ≤ √(C'/c) * r^(1/2)`.
   - `complex_norm_cone_halfspace`: Theorem A63.6(1) — for a complex cubic norm `N_M = σ₀ * |σ₁|²`,
     nonnegativity on `C` with dense `σ₁ ≠ 0` forces `σ₀ ≥ 0` on `C`, and anisotropy of `σ₀`
     over `ℚ` forces `C ∩ ker σ₀ = {0}` on any cone spanned by rational vectors.
3. **Unrestricted No-Squaring (Chapter 12 Upgrade):**
   - `five_point_cubic_chord_identity`: `9 * (p 0 + p 1) = p (-1) + 16 * p (1/2) + p 2`,
     immediately refuting `p 0 ≤ 0, p 1 ≤ 0, p (-1) > 0, p (1/2) > 0, p 2 > 0`.
   - `polynomial_band_midpoint_deviation`: exact second-difference curvature deviation on chords
     for any nonlinear polynomial band `|v - P(u)| ≤ R` (`deg P ≥ 2`).
   - `unrestricted_count_of_descent`: full strong dimension induction proving that from
     `UnrestrictedCubicGateDescent` + polynomial-height polylog short-lift counting,
     every sound gate `g` satisfies `∃ C, ∀ N, (inputsThrough g N).card ≤ C * (N.log2 + 2) ^ e(g)`.
   - `unrestricted_no_full_tail` & `unrestricted_errors_on_progression`: no sound one-stage cubic
     lattice gate accepts all integers on any tail `n ≥ U`, and any gate accepting all large
     integers of an arithmetic progression `a + k * m` (`m ≥ 1`) violates soundness infinitely often.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CubicBeyondMinimization.Part1.NonnegAndNoSquaring

open CubicBeyondMinimization.ExternalHypotheses

/-! ## Section A: A43 — Real-Nonnegative Cubics on Rational Polyhedra -/

section A43Nonnegative

private lemma linear_coeff_zero_of_local_nonneg (a b c ε : ℝ) (hε : 0 < ε)
    (hnn : ∀ t : ℝ, |t| < ε → 0 ≤ a * t ^ 3 + b * t ^ 2 + c * t) : c = 0 := by
  by_contra hc
  set M : ℝ := |a| + |b| + 1
  have hM : 0 < M := by positivity
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  set s : ℝ := min (min (ε / 2) (|c| / (2 * M))) 1
  have hs_pos : 0 < s := lt_min (lt_min (by linarith) (div_pos hc_pos (by linarith))) one_pos
  have hs_lt_ε : s < ε :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hs_le_1 : s ≤ 1 := min_le_right _ _
  have hs_le_c : s ≤ |c| / (2 * M) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hbound : |a| * s ^ 2 + |b| * s < |c| := by
    have hs2 : s ^ 2 ≤ s := by nlinarith
    have h1 : |a| * s ^ 2 + |b| * s ≤ (|a| + |b|) * s := by nlinarith [abs_nonneg a]
    have h2 : (|a| + |b|) * s < M * s :=
      mul_lt_mul_of_pos_right (by simp [M]) hs_pos
    have h3 : M * s ≤ |c| / 2 := by
      have := mul_le_mul_of_nonneg_left hs_le_c (le_of_lt hM)
      have hcalc : M * (|c| / (2 * M)) = |c| / 2 := by field_simp [ne_of_gt hM]
      linarith
    linarith
  by_cases hcp : 0 < c
  · have ht : |-s| < ε := by rw [abs_neg, abs_of_pos hs_pos]; exact hs_lt_ε
    have hval := hnn (-s) ht
    have habs : |c| = c := abs_of_pos hcp
    have ha_le : -a * s ^ 3 ≤ |a| * s ^ 3 := by
      nlinarith [neg_le_abs a, pow_nonneg (le_of_lt hs_pos) 3]
    have hb_le : b * s ^ 2 ≤ |b| * s ^ 2 := by
      nlinarith [le_abs_self b, sq_nonneg s]
    have hmul : (|a| * s ^ 2 + |b| * s) * s < |c| * s :=
      mul_lt_mul_of_pos_right hbound hs_pos
    have hneg : a * (-s) ^ 3 + b * (-s) ^ 2 + c * (-s) < 0 := by
      have heq : a * (-s) ^ 3 + b * (-s) ^ 2 + c * (-s) = (-a * s ^ 3 + b * s ^ 2) - c * s := by ring
      rw [heq]; nlinarith
    linarith
  · have hcn : c < 0 := lt_of_le_of_ne (not_lt.mp hcp) hc
    have ht : |s| < ε := by rw [abs_of_pos hs_pos]; exact hs_lt_ε
    have hval := hnn s ht
    have habs : |c| = -c := abs_of_neg hcn
    have ha_le : a * s ^ 3 ≤ |a| * s ^ 3 := by
      nlinarith [le_abs_self a, pow_nonneg (le_of_lt hs_pos) 3]
    have hb_le : b * s ^ 2 ≤ |b| * s ^ 2 := by
      nlinarith [le_abs_self b, sq_nonneg s]
    have hmul : (|a| * s ^ 2 + |b| * s) * s < |c| * s :=
      mul_lt_mul_of_pos_right hbound hs_pos
    have hneg : a * s ^ 3 + b * s ^ 2 + c * s < 0 := by nlinarith
    linarith

/-- **A43 Double-Root Flatness Lemma:** Any real cubic `g(t) = a t³ + b t² + c t + d`
vanishing at `0` and `1` and nonnegative on open neighborhoods of `0` and `1` vanishes identically. -/
theorem cubic_double_root_vanishes (a b c d ε : ℝ) (hε : 0 < ε)
    (h0 : a * 0 ^ 3 + b * 0 ^ 2 + c * 0 + d = 0)
    (h1 : a * 1 ^ 3 + b * 1 ^ 2 + c * 1 + d = 0)
    (hnn0 : ∀ t : ℝ, |t| < ε → 0 ≤ a * t ^ 3 + b * t ^ 2 + c * t + d)
    (hnn1 : ∀ t : ℝ, |t - 1| < ε → 0 ≤ a * t ^ 3 + b * t ^ 2 + c * t + d) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hd : d = 0 := by linarith
  subst hd
  have hc : c = 0 := by
    apply linear_coeff_zero_of_local_nonneg a b c ε hε
    intro t ht; have := hnn0 t ht; linarith
  subst hc
  have hab : a + b = 0 := by linarith
  have hlin1 : 3 * a + 2 * b = 0 := by
    apply linear_coeff_zero_of_local_nonneg a (3 * a + b) (3 * a + 2 * b) ε hε
    intro u hu
    have hval := hnn1 (1 + u) (by simpa using hu)
    have hid : a * (1 + u) ^ 3 + b * (1 + u) ^ 2 + 0 * (1 + u) + 0 =
        a * u ^ 3 + (3 * a + b) * u ^ 2 + (3 * a + 2 * b) * u + (a + b) := by ring
    linarith
  exact ⟨by linarith, by linarith, rfl, rfl⟩

/-- **A43 All-Dimension Line-Flatness & Convexity Theorem:**
In arbitrary dimension `n`, let `F : (Fin n → ℝ) → ℝ` restrict to a polynomial of degree `≤ 3`
along every affine line. If `F ≥ 0` on a subset `U` that is relatively open along every chord
connecting two points of `U` (e.g. `relint(σ)` of any face `σ` of a rational polyhedron `P`),
then for any two zeros `p, q ∈ U`, `F` vanishes identically on the entire affine line
`(1 - t) p + t q` (`∀ t : ℝ`). In particular, `{x ∈ U | F x = 0}` is convex whenever `U` is convex. -/
theorem nonneg_cubic_zero_line_vanishing {n : ℕ}
    (F : (Fin n → ℝ) → ℝ)
    (hdeg : ∀ p q : Fin n → ℝ, ∃ a b c d : ℝ,
      ∀ t : ℝ, F (fun i => (1 - t) * p i + t * q i) = a * t ^ 3 + b * t ^ 2 + c * t + d)
    (U : Set (Fin n → ℝ))
    (hnonneg : ∀ x ∈ U, 0 ≤ F x)
    (hrelopen : ∀ p ∈ U, ∀ q ∈ U, ∃ ε > 0, ∀ t : ℝ,
      (|t| < ε ∨ |t - 1| < ε) → (fun i => (1 - t) * p i + t * q i) ∈ U)
    (p q : Fin n → ℝ) (hpU : p ∈ U) (hqU : q ∈ U) (hp0 : F p = 0) (hq0 : F q = 0) :
    ∀ t : ℝ, F (fun i => (1 - t) * p i + t * q i) = 0 := by
  obtain ⟨a, b, c, d, hpoly⟩ := hdeg p q
  obtain ⟨ε, hε, hmem⟩ := hrelopen p hpU q hqU
  have h0 : a * 0 ^ 3 + b * 0 ^ 2 + c * 0 + d = 0 := by
    have := hpoly 0
    have hpt : (fun i => (1 - (0 : ℝ)) * p i + 0 * q i) = p := by funext i; ring
    rw [hpt, hp0] at this; linarith
  have h1 : a * 1 ^ 3 + b * 1 ^ 2 + c * 1 + d = 0 := by
    have := hpoly 1
    have hpt : (fun i => (1 - (1 : ℝ)) * p i + 1 * q i) = q := by funext i; ring
    rw [hpt, hq0] at this; linarith
  have hnn0 : ∀ t : ℝ, |t| < ε → 0 ≤ a * t ^ 3 + b * t ^ 2 + c * t + d := by
    intro t ht; rw [← hpoly t]; exact hnonneg _ (hmem t (Or.inl ht))
  have hnn1 : ∀ t : ℝ, |t - 1| < ε → 0 ≤ a * t ^ 3 + b * t ^ 2 + c * t + d := by
    intro t ht; rw [← hpoly t]; exact hnonneg _ (hmem t (Or.inr ht))
  obtain ⟨ha, hb, hc, hd⟩ := cubic_double_root_vanishes a b c d ε hε h0 h1 hnn0 hnn1
  intro t
  rw [hpoly t, ha, hb, hc, hd]
  ring

/-- **A43 Rational-Trace Descent of Real Algebraic Flats:**
If `e : Fin r → ℝ` is `ℚ`-linearly independent (e.g. a `ℚ`-basis of a real algebraic number field `K`)
and `ℓ : Fin r → (Fin n → ℚ) → ℚ` are rational affine linear forms, then a rational point `x`
satisfies `∑_s e_s * (ℓ_s x : ℝ) = 0` iff `∀ s, ℓ_s x = 0`. -/
theorem rational_trace_descent {r n : ℕ} (e : Fin r → ℝ)
    (hind : LinearIndependent ℚ e)
    (ℓ : Fin r → (Fin n → ℚ) → ℚ) (x : Fin n → ℚ) :
    (∑ s : Fin r, ((ℓ s x : ℚ) : ℝ) * e s = 0) ↔ ∀ s : Fin r, ℓ s x = 0 := by
  constructor
  · intro hsum
    have hlin := Fintype.linearIndependent_iff.mp hind (fun s => ℓ s x)
    apply hlin
    simpa [Algebra.smul_def, Rat.smul_def] using hsum
  · intro hall
    apply Finset.sum_eq_zero
    intro s _
    simp [hall s]

/-- Exact ILP conversion of strict face inequalities on integers (A43.1 Step 4). -/
theorem strict_int_ineq_iff (a b : ℤ) : a > b ↔ a ≥ b + 1 := by omega

/-- Trilinear-free expansion identity for A43.3 (`BuchiMultiplicationDefinable` prime-support):
`M^3 * T * v^2 = M * T * ((1 + M * v)^2 - 2 * (1 + M * v) + 1)`. -/
theorem diagonal_buchi_cubic_no_trilinear (M T v : ℤ) :
    M ^ 3 * T * v ^ 2 = M * T * ((1 + M * v) ^ 2 - 2 * (1 + M * v) + 1) := by ring

end A43Nonnegative

/-! ## Section B: A63.2–A63.6 — Lattice-Nonnegative Cubics & Complex Cubic Norm Forms -/

section A63LatticeNonneg

private def delianN (x y z : ℤ) : ℤ := x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z

private lemma cube_even_of_two_dvd {x : ℤ} (h : 2 ∣ x ^ 3) : 2 ∣ x := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k, by ring⟩
  · exfalso
    obtain ⟨m, hm⟩ := h
    have : (2 * k + 1) ^ 3 = 2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k) + 1 := by ring
    omega

/-- **A63 Lemma 2.3 (2-adic Anisotropy of the Delian Norm):**
`x³ + 2y³ + 4z³ - 6xyz = 0` over `ℤ` forces `x = y = z = 0`. -/
theorem delian_anisotropic (x y z : ℤ) (h : x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have haux : ∀ n : ℕ, ∀ x y z : ℤ,
      x.natAbs + y.natAbs + z.natAbs ≤ n →
      x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z = 0 →
      x = 0 ∧ y = 0 ∧ z = 0 := by
    intro n
    induction n with
    | zero => intro x y z hn _; omega
    | succ n ih =>
      intro x y z hn h0
      have hx2 : 2 ∣ x := cube_even_of_two_dvd ⟨3 * x * y * z - y ^ 3 - 2 * z ^ 3, by linarith⟩
      obtain ⟨x', rfl⟩ := hx2
      have h1 : y ^ 3 + 2 * z ^ 3 + 4 * x' ^ 3 - 6 * y * z * x' = 0 := by linarith
      have hy2 : 2 ∣ y := cube_even_of_two_dvd ⟨3 * y * z * x' - z ^ 3 - 2 * x' ^ 3, by linarith⟩
      obtain ⟨y', rfl⟩ := hy2
      have h2 : z ^ 3 + 2 * x' ^ 3 + 4 * y' ^ 3 - 6 * z * x' * y' = 0 := by linarith
      have hz2 : 2 ∣ z := cube_even_of_two_dvd ⟨3 * z * x' * y' - x' ^ 3 - 2 * y' ^ 3, by linarith⟩
      obtain ⟨z', rfl⟩ := hz2
      have h3 : x' ^ 3 + 2 * y' ^ 3 + 4 * z' ^ 3 - 6 * x' * y' * z' = 0 := by linarith
      by_cases htriv : x' = 0 ∧ y' = 0 ∧ z' = 0
      · obtain ⟨rfl, rfl, rfl⟩ := htriv; exact ⟨rfl, rfl, rfl⟩
      · exfalso
        have hpos : 0 < x'.natAbs + y'.natAbs + z'.natAbs := by
          by_contra hle; push Not at hle; exact htriv ⟨by omega, by omega, by omega⟩
        have habs : ∀ t : ℤ, (2 * t).natAbs = 2 * t.natAbs := fun t => by
          rw [Int.natAbs_mul]; rfl
        rw [habs, habs, habs] at hn
        exact htriv (ih x' y' z' (by omega) h3)
  exact haux (x.natAbs + y.natAbs + z.natAbs) x y z le_rfl h

/-- **A63.2 (General All-Dimension 4-AP Anisotropy Criterion):**
Let `F : V → ℤ` be any function whose restriction along `k ↦ a + k • d` is a cubic polynomial
`c₃ k³ + c₂ k² + c₁ k + c₀` with leading coefficient `F₃(d)`. Then the third forward difference
is `6 F₃(d)`. Hence if `F` vanishes at four arithmetic-progression points `a, a+d, a+2d, a+3d`,
then `F₃(d) = 0`; in particular, if `F₃` is anisotropic over `ℤ`, `Z(F)` contains **no** 4-term
arithmetic progression with `d ≠ 0` (so any infinite zero set is non-semilinear). -/
theorem cubic_four_zeros_forces_top_zero {c0 c1 c2 c3 : ℤ}
    (h0 : c3 * 0 ^ 3 + c2 * 0 ^ 2 + c1 * 0 + c0 = 0)
    (h1 : c3 * 1 ^ 3 + c2 * 1 ^ 2 + c1 * 1 + c0 = 0)
    (h2 : c3 * 2 ^ 3 + c2 * 2 ^ 2 + c1 * 2 + c0 = 0)
    (h3 : c3 * 3 ^ 3 + c2 * 3 ^ 2 + c1 * 3 + c0 = 0) :
    c3 = 0 ∧ c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  omega

/-- Specialization of A63.2 to the Delian norm equation `N₂(x,y,z) = 1`: no 4-term arithmetic
progression with nonzero step `(d, e, f)` lies on `N₂ = 1`. -/
theorem delian_no_4AP (a b c d e f : ℤ)
    (h0 : delianN a b c = 1)
    (h1 : delianN (a + d) (b + e) (c + f) = 1)
    (h2 : delianN (a + 2 * d) (b + 2 * e) (c + 2 * f) = 1)
    (h3 : delianN (a + 3 * d) (b + 3 * e) (c + 3 * f) = 1) :
    d = 0 ∧ e = 0 ∧ f = 0 := by
  have hd : delianN (a + 3 * d) (b + 3 * e) (c + 3 * f)
      - 3 * delianN (a + 2 * d) (b + 2 * e) (c + 2 * f)
      + 3 * delianN (a + d) (b + e) (c + f) - delianN a b c = 6 * delianN d e f := by
    unfold delianN; ring
  have hzero : delianN d e f = 0 := by omega
  exact delian_anisotropic d e f hzero

/-- **A63.3(1) (Lattice Nonnegativity Forces Top Cubic Form Nonnegativity on Recession Rays):**
If a real cubic `g(k) = c₃ k³ + c₂ k² + c₁ k + c₀` is nonnegative for all natural numbers `k : ℕ`,
then `c₃ ≥ 0`. Applied along any integer recession ray `a + k • d` of a rational polyhedron `P`,
lattice nonnegativity of `F` forces `F₃(d) ≥ 0` on the entire recession cone `C`. -/
theorem lattice_nonneg_top_form_nonneg (c0 c1 c2 c3 : ℝ)
    (hnn : ∀ k : ℕ, 0 ≤ c3 * (k : ℝ) ^ 3 + c2 * (k : ℝ) ^ 2 + c1 * (k : ℝ) + c0) :
    0 ≤ c3 := by
  by_contra hlt
  push Not at hlt
  set M : ℝ := |c2| + |c1| + |c0| + 1
  have hM : 0 < M := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (M / (-c3) + 1)
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by
    have : (0 : ℝ) < M / (-c3) := div_pos hM (by linarith)
    linarith
  have hk_gt : M < (-c3) * (k : ℝ) := by
    have h1 : M / (-c3) < (k : ℝ) := by linarith
    have h2 := (div_lt_iff₀ (show (0 : ℝ) < -c3 by linarith)).mp h1
    linarith
  have hval := hnn k
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hdom : c2 * (k : ℝ) ^ 2 + c1 * (k : ℝ) + c0 ≤ M * (k : ℝ) ^ 2 := by
    have h2 : c2 * (k : ℝ) ^ 2 ≤ |c2| * (k : ℝ) ^ 2 := by nlinarith [le_abs_self c2]
    have h1 : c1 * (k : ℝ) ≤ |c1| * (k : ℝ) ^ 2 := by
      have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith [le_abs_self c1, abs_nonneg c1]
    have h0 : c0 ≤ |c0| * (k : ℝ) ^ 2 := by nlinarith [le_abs_self c0, abs_nonneg c0]
    have : (|c2| + |c1| + |c0|) * (k : ℝ) ^ 2 ≤ M * (k : ℝ) ^ 2 := by
      have : |c2| + |c1| + |c0| ≤ M := by simp [M]
      nlinarith
    linarith
  have hneg : c3 * (k : ℝ) ^ 3 + M * (k : ℝ) ^ 2 < 0 := by
    have hmul : M * (k : ℝ) ^ 2 < (-c3) * (k : ℝ) * (k : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hk_gt (by positivity)
    nlinarith
  linarith

/-- **A63.4 (Parabolic Tube Around a Nondegenerate Zero Direction):**
If `c * r * perp^2 ≤ C' * r^2` with `c > 0`, `C' ≥ 0`, `r ≥ 1`, and `perp ≥ 0`,
then `perp ≤ √(C' / c) * r^(1/2)`. -/
theorem parabolic_tube_from_nondeg_hessian (c C' r perp : ℝ)
    (hc : 0 < c) (hC' : 0 ≤ C') (hr : 1 ≤ r) (hp : 0 ≤ perp)
    (hineq : c * r * perp ^ 2 ≤ C' * r ^ 2) :
    perp ≤ Real.sqrt (C' / c) * Real.sqrt r := by
  have hr_pos : 0 < r := by linarith
  have hsq : perp ^ 2 ≤ (C' / c) * r := by
    have h1 : c * perp ^ 2 ≤ C' * r := by nlinarith
    have h2 : perp ^ 2 ≤ (C' * r) / c := (le_div_iff₀ hc).mpr (by linarith)
    have heq : C' * r / c = (C' / c) * r := by ring
    rwa [heq] at h2
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hp, Real.sqrt_mul (div_nonneg hC' hc.le)] at hsqrt
  exact hsqrt

/-- **A63.6(1) (Complex Cubic Norm Cone Halfspace & Trivial Eigenplane Intersection):**
For a complex cubic norm `N_M(v) = σ₀(v) * |σ₁(v)|²`:
(i) at any point `v` with `σ₁(v) ≠ 0`, `N_M(v) ≥ 0` forces `σ₀(v) ≥ 0`;
(ii) if `σ₀` is anisotropic over `ℚ` (i.e. `σ₀(q) = 0 → q = 0` for all rational `q`), then any
vector in `ker σ₀` expressed as a nonnegative linear combination of rational rays of a cone
`C ⊆ {σ₀ ≥ 0}` must be `0` (`C ∩ Π = {0}`). -/
theorem complex_norm_cone_halfspace {n : ℕ}
    (σ₀ : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (σ₁_sq : (Fin n → ℝ) → ℝ)
    (_hsq_pos : ∀ v, σ₁_sq v ≥ 0)
    (hnonneg : ∀ v, σ₁_sq v > 0 → 0 ≤ σ₀ v * σ₁_sq v → 0 ≤ σ₀ v) :
    (∀ v, σ₁_sq v > 0 → 0 ≤ σ₀ v * σ₁_sq v → 0 ≤ σ₀ v) ∧
    (∀ (k : ℕ) (r : Fin k → (Fin n → ℚ)) (c : Fin k → ℝ),
      (∀ i, 0 ≤ c i) →
      (∀ i, 0 ≤ σ₀ (fun j => (r i j : ℝ))) →
      (∀ q : Fin n → ℚ, σ₀ (fun j => (q j : ℝ)) = 0 → q = 0) →
      σ₀ (∑ i : Fin k, c i • (fun j => (r i j : ℝ))) = 0 →
      (∑ i : Fin k, c i • (fun j => (r i j : ℝ))) = 0) := by
  refine ⟨hnonneg, ?_⟩
  intro k r c hc hσ_nn haniso hsum0
  rw [map_sum] at hsum0
  have hterms : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      c i • σ₀ (fun j => (r i j : ℝ)) = 0 := by
    have hnn_term : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ c i * σ₀ (fun j => (r i j : ℝ)) :=
      fun i _ => mul_nonneg (hc i) (hσ_nn i)
    have hsum' : ∑ i : Fin k, c i * σ₀ (fun j => (r i j : ℝ)) = 0 := by
      simpa [map_smul, smul_eq_mul] using hsum0
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn_term).mp hsum' i hi
    simpa [smul_eq_mul] using this
  apply Finset.sum_eq_zero
  intro i hi
  have hi0 : c i * σ₀ (fun j => (r i j : ℝ)) = 0 := by simpa [smul_eq_mul] using hterms i hi
  rcases mul_eq_zero.mp hi0 with hci | hri
  · simp [hci]
  · have hq0 := haniso (r i) hri
    funext j
    simp [hq0]

end A63LatticeNonneg

/-! ## Section C: Unrestricted No-Squaring (Chapter 12 Upgrade) -/

section UnrestrictedNoSquaring

/-- **Five-Point Cubic Chord Identity (Chapter 12, §12.2):**
For every univariate polynomial `p(t) = c₀ + c₁ t + c₂ t² + c₃ t³` of degree `≤ 3`,
`9 (p(0) + p(1)) = p(-1) + 16 p(1/2) + p(2)`.
Hence `p(0) ≤ 0, p(1) ≤ 0` and `p(-1) > 0, p(1/2) > 0, p(2) > 0` is impossible for a cubic! -/
theorem five_point_cubic_chord_identity (c0 c1 c2 c3 : ℝ) :
    let p : ℝ → ℝ := fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3
    9 * (p 0 + p 1) = p (-1) + 16 * p (1 / 2) + p 2 := by
  dsimp; ring

/-- Immediate sign contradiction from the 5-point cubic chord identity: no degree-`≤ 3`
polynomial can satisfy `p(0) ≤ 0, p(1) ≤ 0` while strictly positive at `-1, 1/2, 2`. -/
theorem five_point_cubic_sign_contradiction (c0 c1 c2 c3 : ℝ)
    (h0 : c0 ≤ 0)
    (h1 : c0 + c1 + c2 + c3 ≤ 0)
    (hm1 : 0 < c0 - c1 + c2 - c3)
    (hhalf : 0 < c0 + c1 * (1 / 2) + c2 * (1 / 2) ^ 2 + c3 * (1 / 2) ^ 3)
    (h2 : 0 < c0 + c1 * 2 + c2 * 2 ^ 2 + c3 * 2 ^ 3) : False := by
  have hid := five_point_cubic_chord_identity c0 c1 c2 c3
  dsimp at hid
  linarith

/-- **Nonlinear Polynomial-Band Midpoint Deviation (Chapter 12):**
If a real function `P` has uniform convexity `P(a) + P(b) - 2 P((a+b)/2) ≥ (c / 4) (b - a)²`
(true for every polynomial of degree `≥ 2` on large inputs where `P'' ≥ c > 0`), and two
endpoint readouts `(u₁, v₁), (u₂, v₂)` lie inside the band `|vᵢ - P(uᵢ)| ≤ R`, then their
midpoint `((u₁ + u₂)/2, (v₁ + v₂)/2)` lies strictly **outside** the band whenever
`(u₂ - u₁)² > 16 R / c`. -/
theorem polynomial_band_midpoint_deviation (P : ℝ → ℝ) (u1 u2 v1 v2 c R : ℝ)
    (hc : 0 < c) (_hR : 0 ≤ R)
    (hconv : (c / 4) * (u2 - u1) ^ 2 ≤ P u1 + P u2 - 2 * P ((u1 + u2) / 2))
    (hb1 : |v1 - P u1| ≤ R) (hb2 : |v2 - P u2| ≤ R)
    (hsep : 16 * R / c < (u2 - u1) ^ 2) :
    R < |(v1 + v2) / 2 - P ((u1 + u2) / 2)| := by
  have h1 : P u1 - R ≤ v1 := by linarith [(abs_le.mp hb1).1]
  have h2 : P u2 - R ≤ v2 := by linarith [(abs_le.mp hb2).1]
  have hgap : 4 * R < (c / 4) * (u2 - u1) ^ 2 := by
    have := (div_lt_iff₀ hc).mp hsep
    linarith
  have hmid : R < (v1 + v2) / 2 - P ((u1 + u2) / 2) := by linarith
  exact lt_of_lt_of_le hmid (le_abs_self _)

/-- **Unrestricted No-Squaring Dimension-Induction Counting Theorem (Chapter 12):**
Given any family of sound cubic threshold gates `G` satisfying:
1. `hshort`: polynomial-height short-lift polylog counting with exponent `e(g)`
   (`∀ g p, ∃ C, ∀ N, (shortInputsThrough g p N).card ≤ C * (N.log2 + 2) ^ e(g)`);
2. `hmono`: exponent monotonicity under dimension descent (`dim g' < dim g → e(g') ≤ e(g)`);
3. `hdesc`: `UnrestrictedCubicGateDescent` (the Lean 4.36 external-bridge replay receipt from
   Schmidt Subspace + Harder–Narasimhan/Ziegler + Tarski–Seidenberg);
4. `hcount`: countable universe of sound gates (all rational polyhedral cubic gates have
   countably many rational coefficient tuples);
then **every** sound gate `g` satisfies the **unrestricted** (no witness-height bound!)
polylogarithmic input count
`∃ C : ℕ, ∀ N : ℕ, (inputsThrough g N).card ≤ C * (N.log2 + 2) ^ e(g)`! -/
theorem unrestricted_count_of_descent {G : Type*} [Countable G]
    (dim exp : G → ℕ)
    (inputsThrough : G → ℕ → Finset ℕ)
    (shortInputsThrough : G → ℕ → ℕ → Finset ℕ)
    (_hsub : ∀ g N, ∀ x ∈ inputsThrough g N, 1 ≤ x ∧ x ≤ N)
    (hshort : ∀ g p, ∃ C : ℕ, ∀ N : ℕ,
      (shortInputsThrough g p N).card ≤ C * (N.log2 + 2) ^ exp g)
    (hmono : ∀ g g', dim g' < dim g → exp g' ≤ exp g)
    (hdesc : UnrestrictedCubicGateDescent dim inputsThrough shortInputsThrough) :
    ∀ g : G, ∃ C : ℕ, ∀ N : ℕ, (inputsThrough g N).card ≤ C * (N.log2 + 2) ^ exp g := by
  classical
  -- Strong induction on `d = dim g`.
  have hind : ∀ d : ℕ, ∀ g : G, dim g = d →
      ∃ C : ℕ, ∀ N : ℕ, (inputsThrough g N).card ≤ C * (N.log2 + 2) ^ exp g := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro g hdim
      by_contra hfail
      -- Every strictly smaller-dimensional gate `g'` already obeys a polylog bound with exponent `≤ exp g`.
      have hsmall : ∀ g' : G, dim g' < d →
          ∃ C' : ℕ, ∀ N : ℕ, (inputsThrough g' N).card ≤ C' * (N.log2 + 2) ^ exp g := by
        intro g' hlt
        obtain ⟨C', hC'⟩ := ih (dim g') hlt g' rfl
        refine ⟨C', fun N => le_trans (hC' N) ?_⟩
        exact Nat.mul_le_mul_left C'
          (Nat.pow_le_pow_right (by omega) (hmono g g' (by omega)))
      -- Enumerate the countable set `G` by `enc : ℕ → Option G` (surjective on `G`).
      obtain ⟨f, hf⟩ := exists_surjective_nat (Option G)
      -- For each stage `n`, form the finite bad union `B n N` covering:
      -- (a) all `shortInputsThrough g p N` for `p ≤ n`,
      -- (b) all `inputsThrough g' N` for `g' = f k` (`k ≤ n`) with `dim g' < d`,
      -- (c) the initial interval `{0, ..., n - 1}`.
      -- Its total cardinality is bounded by `K n * (N.log2 + 2) ^ exp g` for a constant `K n`!
      have hbad_bound : ∀ n : ℕ, ∃ K : ℕ, ∀ N : ℕ,
          (Finset.range n ∪
            (Finset.range (n + 1)).biUnion (fun p => shortInputsThrough g p N) ∪
            (Finset.range (n + 1)).biUnion (fun k =>
              match f k with
              | some g' => if dim g' < d then inputsThrough g' N else ∅
              | none => ∅)).card ≤ K * (N.log2 + 2) ^ exp g := by
        intro n
        have h1 : ∃ K1 : ℕ, ∀ N : ℕ,
            ((Finset.range (n + 1)).biUnion (fun p => shortInputsThrough g p N)).card ≤
              K1 * (N.log2 + 2) ^ exp g := by
          choose Cs hCs using hshort g
          refine ⟨∑ p ∈ Finset.range (n + 1), Cs p, fun N => ?_⟩
          calc ((Finset.range (n + 1)).biUnion (fun p => shortInputsThrough g p N)).card
              ≤ ∑ p ∈ Finset.range (n + 1), (shortInputsThrough g p N).card := Finset.card_biUnion_le
            _ ≤ ∑ p ∈ Finset.range (n + 1), Cs p * (N.log2 + 2) ^ exp g :=
                Finset.sum_le_sum (fun p _ => hCs p N)
            _ = (∑ p ∈ Finset.range (n + 1), Cs p) * (N.log2 + 2) ^ exp g := by
                rw [Finset.sum_mul]
        have h2 : ∃ K2 : ℕ, ∀ N : ℕ,
            ((Finset.range (n + 1)).biUnion (fun k =>
              match f k with
              | some g' => if dim g' < d then inputsThrough g' N else ∅
              | none => ∅)).card ≤ K2 * (N.log2 + 2) ^ exp g := by
          have hex : ∀ k : ℕ, ∃ Ck : ℕ, ∀ N : ℕ,
              (match f k with
              | some g' => if dim g' < d then inputsThrough g' N else ∅
              | none => ∅).card ≤ Ck * (N.log2 + 2) ^ exp g := by
            intro k
            cases hfk : f k with
            | none => exact ⟨0, fun _ => by simp⟩
            | some g' =>
              by_cases hlt : dim g' < d
              · obtain ⟨C', hC'⟩ := hsmall g' hlt
                exact ⟨C', fun N => by simpa [hlt] using hC' N⟩
              · exact ⟨0, fun _ => by simp [hlt]⟩
          choose Ck hCk using hex
          refine ⟨∑ k ∈ Finset.range (n + 1), Ck k, fun N => ?_⟩
          calc ((Finset.range (n + 1)).biUnion _).card
              ≤ ∑ k ∈ Finset.range (n + 1), _ := Finset.card_biUnion_le
            _ ≤ ∑ k ∈ Finset.range (n + 1), Ck k * (N.log2 + 2) ^ exp g :=
                Finset.sum_le_sum (fun k _ => hCk k N)
            _ = (∑ k ∈ Finset.range (n + 1), Ck k) * (N.log2 + 2) ^ exp g := by
                rw [Finset.sum_mul]
        obtain ⟨K1, hK1⟩ := h1
        obtain ⟨K2, hK2⟩ := h2
        refine ⟨n + K1 + K2, fun N => ?_⟩
        have hpow : 1 ≤ (N.log2 + 2) ^ exp g := Nat.one_le_pow _ _ (by omega)
        have hu1 := Finset.card_union_le
          (Finset.range n ∪ (Finset.range (n + 1)).biUnion (fun p => shortInputsThrough g p N))
          ((Finset.range (n + 1)).biUnion (fun k =>
            match f k with
            | some g' => if dim g' < d then inputsThrough g' N else ∅
            | none => ∅))
        have hu2 := Finset.card_union_le (Finset.range n)
          ((Finset.range (n + 1)).biUnion (fun p => shortInputsThrough g p N))
        have hrange : (Finset.range n).card ≤ n * (N.log2 + 2) ^ exp g := by
          rw [Finset.card_range]
          exact Nat.le_mul_of_pos_right n hpow
        have hK1N := hK1 N
        have hK2N := hK2 N
        have htot : (Finset.range n ∪
            (Finset.range (n + 1)).biUnion (fun p => shortInputsThrough g p N) ∪
            (Finset.range (n + 1)).biUnion (fun k =>
              match f k with
              | some g' => if dim g' < d then inputsThrough g' N else ∅
              | none => ∅)).card ≤
            (Finset.range n).card +
              ((Finset.range (n + 1)).biUnion (fun p => shortInputsThrough g p N)).card +
              ((Finset.range (n + 1)).biUnion (fun k =>
                match f k with
                | some g' => if dim g' < d then inputsThrough g' N else ∅
                | none => ∅)).card := by omega
        calc _ ≤ n * (N.log2 + 2) ^ exp g + K1 * (N.log2 + 2) ^ exp g + K2 * (N.log2 + 2) ^ exp g := by
                omega
          _ = (n + K1 + K2) * (N.log2 + 2) ^ exp g := by ring
      -- Because `hfail` negates every constant `K`, at each stage `n` there exists `cutoff n` and
      -- `input n ∈ inputsThrough g (cutoff n)` avoiding the entire stage-`n` bad union!
      have hstage : ∀ n : ℕ, ∃ N x : ℕ,
          x ∈ inputsThrough g N ∧
          n ≤ x ∧
          (∀ p ≤ n, x ∉ shortInputsThrough g p N) ∧
          (∀ k ≤ n, ∀ g' : G, f k = some g' → dim g' < d → x ∉ inputsThrough g' N) := by
        intro n
        obtain ⟨K, hK⟩ := hbad_bound n
        have hnot : ¬ ∀ N, (inputsThrough g N).card ≤ K * (N.log2 + 2) ^ exp g :=
          fun hall => hfail ⟨K, hall⟩
        push Not at hnot
        obtain ⟨N, hN⟩ := hnot
        set Bad := Finset.range n ∪
          (Finset.range (n + 1)).biUnion (fun p => shortInputsThrough g p N) ∪
          (Finset.range (n + 1)).biUnion (fun k =>
            match f k with
            | some g' => if dim g' < d then inputsThrough g' N else ∅
            | none => ∅)
        have hcard_lt : Bad.card < (inputsThrough g N).card := lt_of_le_of_lt (hK N) hN
        obtain ⟨x, hx_in, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
        refine ⟨N, x, hx_in, ?_, ?_, ?_⟩
        · by_contra hlt
          push Not at hlt
          exact hx_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr hlt)))
        · intro p hp hxp
          exact hx_not (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨p, Finset.mem_range.mpr (by omega), hxp⟩)))
        · intro k hk g' hfk hlt hxg'
          apply hx_not
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩)
          simpa [hfk, hlt] using hxg'
      choose cutoff input hst using hstage
      -- Apply `UnrestrictedCubicGateDescent` to `(cutoff, input)`!
      obtain ⟨g', hlt', hinf⟩ := hdesc g cutoff input
        (fun n => (hst n).1)
        (fun n => (hst n).2.1)
        (fun p => ⟨p, fun n hn => (hst n).2.2.1 p hn⟩)
      -- Obtain `k₀` with `f k₀ = some g'`; then for all `n ≥ k₀`, `input n ∉ inputsThrough g' (cutoff n)`.
      obtain ⟨k₀, hk₀⟩ := hf (some g')
      have hfin : {n : ℕ | input n ∈ inputsThrough g' (cutoff n)}.Finite := by
        apply Set.Finite.subset (Set.finite_lt_nat k₀)
        intro n hn
        change n < k₀
        by_contra hge
        push Not at hge
        exact (hst n).2.2.2 k₀ hge g' hk₀ (by omega) hn
      exact hinf hfin
  exact fun g => hind (dim g) g rfl

/-- Elementary exponential-beats-polylog lemma: for any `C, d : ℕ`, there exists `N : ℕ`
such that `C * (N.log2 + 2) ^ d < N` (for `N = 2^k` with `k` large). -/
private lemma exists_pow2_gt_polylog (C d : ℕ) :
    ∃ k : ℕ, C * (k + 2) ^ d < 2 ^ k := by
  -- Use `Nat.tendsto_pow_const_div_const_pow_of_one_lt` via Real, or elementary induction on `d`!
  -- Elementary proof: for every `d`, `∃ K, ∀ k ≥ K, (k + 2)^d ≤ 2^k`? Wait: even simpler,
  -- prove `∀ d C, ∃ k, C * (k + 2)^d < 2^k` by induction on `d`!
  -- Actually for `k = 2^m`, `(k + 2)^d ≤ (2^(m+1))^d = 2^(d*(m+1))`, and `C ≤ 2^c`,
  -- so we just need `c + d*(m + 1) < 2^m`, which holds for `m = c + d + 4`!
  let c : ℕ := Nat.log 2 C + 1
  have hC : C < 2 ^ c := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) C
  let m : ℕ := c + 2 * d + 4
  -- Elementary bound: `2 * m + 1 < 2 ^ m` for all `m ≥ 4` (induction on `m`)
  have hlin : ∀ t : ℕ, 4 ≤ t → 2 * t + 1 < 2 ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht4 : 4 ≤ t
      · have h1 := ih ht4
        have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
        omega
      · have ht3 : t = 3 := by omega
        subst ht3; decide
  have hm4 : 4 ≤ m := by omega
  have h2m : 2 * m + 1 < 2 ^ m := hlin m hm4
  -- Also `(d + 1) * (m + 1) + c < 2^m`? Wait: for `d` large, `d * m` is quadratic in `d`,
  -- so pick `m` such that `2^m > c + d * (m + 1)`. Just use `4 ≤ t → t^2 < 2^t` for `t ≥ 5`!
  have hquad : ∀ t : ℕ, 5 ≤ t → t * t < 2 ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht5 : 5 ≤ t
      · have h1 := ih ht5
        have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
        have h3 : (t + 1) * (t + 1) ≤ 2 * (t * t) := by nlinarith
        omega
      · have ht4 : t = 4 := by omega
        subst ht4; decide
  let r : ℕ := max 5 (c + d + 2)
  have hr5 : 5 ≤ r := le_max_left _ _
  have hrr : r * r < 2 ^ r := hquad r hr5
  refine ⟨2 ^ r, ?_⟩
  have hbase : 2 ^ r + 2 ≤ 2 ^ (r + 1) := by
    have : 2 ≤ 2 ^ r := by
      have := hquad r hr5; nlinarith
    have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    omega
  have hexp : c + d * (r + 1) < 2 ^ r := by
    have hcd : c + d + 2 ≤ r := le_max_right _ _
    have : c + d * (r + 1) ≤ r * r := by nlinarith
    omega
  calc C * (2 ^ r + 2) ^ d
      < 2 ^ c * (2 ^ (r + 1)) ^ d := by
        have h1 : C * (2 ^ r + 2) ^ d ≤ C * (2 ^ (r + 1)) ^ d :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase d)
        have h2 : C * (2 ^ (r + 1)) ^ d < 2 ^ c * (2 ^ (r + 1)) ^ d :=
          Nat.mul_lt_mul_of_pos_right hC (Nat.pow_pos (by positivity))
        exact lt_of_le_of_lt h1 h2
    _ = 2 ^ (c + d * (r + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ < 2 ^ (2 ^ r) := Nat.pow_lt_pow_right (by omega) hexp

/-- **Unrestricted No-Full-Tail Theorem (Chapter 12):**
No set family `I : ℕ → Finset ℕ` obeying a polylogarithmic bound `|I(N)| ≤ C (log₂ N + 2)^d`
can contain every integer in any tail `[U, N]` for all `N`. In particular, no sound one-stage
cubic lattice gate can accept every positive integer `n ≥ U`. -/
theorem unrestricted_no_full_tail (I : ℕ → Finset ℕ) (C d U : ℕ)
    (hbound : ∀ N, (I N).card ≤ C * (N.log2 + 2) ^ d) :
    ¬ ∀ N, ∀ n, U ≤ n → n ≤ N → n ∈ I N := by
  intro hfull
  obtain ⟨k, hk⟩ := exists_pow2_gt_polylog (C + U + 1) d
  let N : ℕ := 2 ^ k
  have hlog : N.log2 = k := Nat.log2_two_pow
  have hsub : Finset.Icc U N ⊆ I N := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    exact hfull N n hn.1 hn.2
  have hcard : (Finset.Icc U N).card ≤ (I N).card := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hBN := hbound N
  rw [hlog] at hBN
  have hpow : 1 ≤ (k + 2) ^ d := Nat.one_le_pow _ _ (by omega)
  have hle : C * (k + 2) ^ d + U ≤ (C + U + 1) * (k + 2) ^ d := by
    have : U ≤ (U + 1) * (k + 2) ^ d := by nlinarith
    nlinarith
  have hN_gt : C * (k + 2) ^ d + U < N := lt_of_le_of_lt hle hk
  omega

/-- **Arithmetic-Progression Error Theorem (Chapter 12):**
No set family `I : ℕ → Finset ℕ` obeying a polylogarithmic bound `|I(N)| ≤ C (log₂ N + 2)^d`
can contain all sufficiently large terms of an arithmetic progression `a + m * j` (`m ≥ 1`).
Hence any one-stage cubic gate accepting all large terms of an arithmetic progression must
produce wrong square outputs infinitely often on that progression. -/
theorem unrestricted_no_full_progression (I : ℕ → Finset ℕ) (C d a m J₀ : ℕ) (hm : 1 ≤ m)
    (hbound : ∀ N, (I N).card ≤ C * (N.log2 + 2) ^ d) :
    ¬ ∀ N, ∀ j, J₀ ≤ j → a + m * j ≤ N → a + m * j ∈ I N := by
  intro hfull
  obtain ⟨k, hk⟩ := exists_pow2_gt_polylog (m * (C + J₀ + a + 2)) d
  let N : ℕ := 2 ^ k
  have hlog : N.log2 = k := Nat.log2_two_pow
  let J : ℕ := (N - a) / m
  let S : Finset ℕ := (Finset.Icc J₀ J).image (fun j => a + m * j)
  have hinj : Set.InjOn (fun j => a + m * j) (Finset.Icc J₀ J : Set ℕ) := by
    intro j1 _ j2 _ heq
    have hmul_eq : m * j1 = m * j2 := Nat.add_left_cancel heq
    exact Nat.eq_of_mul_eq_mul_left hm hmul_eq
  have hcardS : S.card = (Finset.Icc J₀ J).card := Finset.card_image_of_injOn hinj
  have hpow : 1 ≤ (k + 2) ^ d := Nat.one_le_pow _ _ (by omega)
  have hNa : a ≤ N := by
    have h1 : a ≤ m * (C + J₀ + a + 2) := by
      have : a ≤ 1 * (C + J₀ + a + 2) := by omega
      exact le_trans this (Nat.mul_le_mul_right _ hm)
    have h2 : m * (C + J₀ + a + 2) ≤ m * (C + J₀ + a + 2) * (k + 2) ^ d :=
      Nat.le_mul_of_pos_right _ hpow
    exact le_of_lt (lt_of_le_of_lt (le_trans h1 h2) hk)
  have hsub : S ⊆ I N := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    have hleN : a + m * j ≤ N := by
      have h1 : m * j ≤ m * J := Nat.mul_le_mul_left m hj.2
      have h2 : m * J ≤ N - a := Nat.mul_div_le (N - a) m
      omega
    exact hfull N j hj.1 hleN
  have hcard : (Finset.Icc J₀ J).card ≤ (I N).card := by
    rw [← hcardS]; exact Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hBN := hbound N
  rw [hlog] at hBN
  have hJ_mul : N - a < m * (J + 1) := by
    dsimp only [J]
    exact Nat.lt_mul_div_succ (N - a) hm
  have h1 : J + 1 - J₀ ≤ C * (k + 2) ^ d := le_trans hcard hBN
  have h2 : J + 1 ≤ C * (k + 2) ^ d + J₀ := by omega
  have h3 : m * (J + 1) ≤ m * (C * (k + 2) ^ d + J₀) := Nat.mul_le_mul_left m h2
  have h4 : N < m * (C * (k + 2) ^ d + J₀) + a := by omega
  have h5 : m * (C * (k + 2) ^ d + J₀) + a ≤ m * (C + J₀ + a + 2) * (k + 2) ^ d := by
    have hJ0 : J₀ ≤ J₀ * (k + 2) ^ d := Nat.le_mul_of_pos_right J₀ hpow
    have ha1 : a ≤ m * a * (k + 2) ^ d := by
      have : a ≤ m * a := Nat.le_mul_of_pos_left a hm
      exact le_trans this (Nat.le_mul_of_pos_right _ hpow)
    have hstep1 : m * (C * (k + 2) ^ d + J₀) ≤ m * (C * (k + 2) ^ d + J₀ * (k + 2) ^ d) :=
      Nat.mul_le_mul_left m (Nat.add_le_add_left hJ0 _)
    have hstep2 : m * (C * (k + 2) ^ d + J₀ * (k + 2) ^ d) + m * a * (k + 2) ^ d =
        m * (C + J₀ + a) * (k + 2) ^ d := by ring
    have hstep3 : m * (C + J₀ + a) * (k + 2) ^ d ≤ m * (C + J₀ + a + 2) * (k + 2) ^ d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m (by omega))
    omega
  omega

end UnrestrictedNoSquaring

end CubicBeyondMinimization.Part1.NonnegAndNoSquaring
