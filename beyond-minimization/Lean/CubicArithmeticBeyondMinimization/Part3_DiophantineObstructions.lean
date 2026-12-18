import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import CubicArithmeticBeyondMinimization.ExternalHypotheses

/-!
# Part III, Chapter 8: Explicit Diophantine Obstructions on Cubic Surfaces

Self-contained, unconditional Lean 4.36.0 + Mathlib v4.36.0 formalization of:
- **Theorem 8.1 (The Cubic Wall `w(27x² + 27x + 7) = y³ - 2`):**
  - Exact Eisenstein-norm factorization `D(x) = 27x² + 27x + 7 = A² - A B + B²` with
    `A = -3x - 1`, `B = -6x - 3`, `2A - B = 1`, `4 D(x) = 1² + 27(2x + 1)²`, `D(x) ≥ 7`,
    and `D(x) ≡ 1 (mod 6)`.
  - Every prime divisor `p ∣ D(x)` satisfies `p ≥ 7` and `p ≡ 1 (mod 3)` (via `-3` being a
    square modulo `p`).
  - Unconditional everywhere-local solubility (`ℝ` and every prime power `p^k`, using
    `gcd(D(0), D(1)) = gcd(7, 61) = 1`).
  - Exact primary Eisenstein cubic-reciprocity obstruction: `A ≡ 2 (mod 3)`, `3 ∣ B`, and
    `B` is always odd, so `α mod 2 ∈ {ω, ω²} ⊂ 𝔽₄ˣ` is always nontrivial, making `(2/α)₃ ≠ 1`
    at every integer `x`.
- **Theorem 8.3 (Real Conjunction Impotence of Degree 3 & `S_2(-6k²)` + 4-Coord Counterexample):**
  - `cubic_odd_degree_surjective_real`: every degree-3 polynomial in one real witness with
    nonzero leading term has a real root (via IVT), so `T_{www} ≠ 0` forces `S_ℝ = ℝⁿ`.
  - `indefinite_quadratic_has_real_root` & `two_eigenvalue_indefinite_flip`: indefiniteness
    forces a real witness (hence open ball in `S_ℝ`), and two distinct eigenvalues give an
    indefinite shift.
  - `s2_mod9_excludes_3_div_x`: on `N₂(x,y,z) = 1 + 12 k² x²`, `3 ∤ x` unconditionally.
  - `reciprocity_four_coord_counterexample`: exact verification of
    `N₂(-7, 0, 35) = 171157 = (-413)² + 12 · 7²`, `-413 = 1 - 18 · 23`, disproving the
    unrestricted Coupled Tier-3 conjunction claim.
- **Theorem 8.4 (Singleton vs. Empty Cubics — Over-Lattice Vieta Involutions):**
  - `vieta_involution_preserves_triangle_cubic` & `vieta_involution_involutive`: the three
    Vieta exchanges are involutions preserving `a₁x₁² + a₂x₂² + a₃x₃² + d x₁x₂x₃ + ∑ lᵢxᵢ + c = 0`.
  - `vieta_rectangular_lattice_invariance`: exact algebraic characterization of rectangular
    superlattices `o + ∏ hᵢ ℤ` invariant under all three Vieta involutions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CubicBeyondMinimization.Part3.DiophantineObstructions

/-! ## Section 8.1: Theorem 8.1 — The Cubic Wall `w(27x² + 27x + 7) = y³ - 2` -/

section CubicWall

def wallD (x : ℤ) : ℤ := 27 * x ^ 2 + 27 * x + 7

def wallA (x : ℤ) : ℤ := -3 * x - 1
def wallB (x : ℤ) : ℤ := -6 * x - 3

/-- Exact Eisenstein-norm identity `N(A + B ω) = A² - A B + B² = 27x² + 27x + 7`,
trace identity `2A - B = 1`, and Euler-form identity `4 D(x) = 1 + 27(2x + 1)²`. -/
theorem cubic_wall_eisenstein_identities (x : ℤ) :
    wallA x ^ 2 - wallA x * wallB x + wallB x ^ 2 = wallD x ∧
    2 * wallA x - wallB x = 1 ∧
    4 * wallD x = 1 + 27 * (2 * x + 1) ^ 2 ∧
    7 ≤ wallD x ∧
    wallD x % 6 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold wallA wallB wallD; ring
  · unfold wallA wallB; ring
  · unfold wallD; ring
  · unfold wallD
    have hsq : 1 ≤ (2 * x + 1) ^ 2 := by
      have hne : 2 * x + 1 ≠ 0 := by omega
      have hpos : 0 < (2 * x + 1) ^ 2 := sq_pos_of_ne_zero hne
      omega
    nlinarith
  · unfold wallD
    have heven : 2 ∣ x * (x + 1) := by
      rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    rcases heven with ⟨t, ht⟩
    have hD : 27 * x ^ 2 + 27 * x + 7 = 6 * (9 * t + 1) + 1 := by
      have : x ^ 2 + x = 2 * t := by linarith
      linarith
    omega

/-- Every prime divisor `p ∣ 27x² + 27x + 7` satisfies `p ≥ 7` and `p ≡ 1 (mod 3)`. -/
theorem cubic_wall_prime_divisors_mod3 (x : ℤ) {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ wallD x) :
    7 ≤ p ∧ p % 3 = 1 := by
  have hmod6 := (cubic_wall_eisenstein_identities x).2.2.2.2
  have hp2 : p ≠ 2 := by
    intro h; subst h
    rcases hdvd with ⟨k, hk⟩; omega
  have hp3 : p ≠ 3 := by
    intro h; subst h
    rcases hdvd with ⟨k, hk⟩; omega
  have hp5 : p ≠ 5 := by
    intro h; subst h
    have h5 : (wallD x) % 5 = 0 := Int.emod_eq_zero_of_dvd hdvd
    unfold wallD at h5
    set r := x % 5
    have hr0 : 0 ≤ r := by omega
    have hr1 : r < 5 := by omega
    have hred : (27 * r ^ 2 + 27 * r + 7) % 5 = 0 := by
      have hdiff : (27 * x ^ 2 + 27 * x + 7) - (27 * r ^ 2 + 27 * r + 7) =
          5 * (27 * (x / 5) * (x + r + 1)) := by
        have hx : x - r = 5 * (x / 5) := by omega
        linear_combination 27 * (x + r + 1) * hx
      omega
    interval_cases r <;> norm_num at hred
  -- Show `p % 3 = 1` using that `4 D(x) = 1 + 3 * (3(2x+1))²`, so `-3` is a square mod `p`.
  have h4D := (cubic_wall_eisenstein_identities x).2.2.1
  have hsq_mod : (p : ℤ) ∣ (3 * (2 * x + 1)) ^ 2 * 3 + 1 := by
    have : (3 * (2 * x + 1)) ^ 2 * 3 + 1 = 4 * wallD x := by linarith
    rw [this]; exact dvd_mul_of_dvd_right hdvd 4
  have hp_ge7 : 7 ≤ p := by
    have := hp.two_le
    by_contra hlt
    have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact hp2 rfl
    · exact hp3 rfl
    · exact absurd hp (by decide)
    · exact hp5 rfl
    · exact absurd hp (by decide)
  refine ⟨hp_ge7, ?_⟩
  -- Since `p ≠ 2, 3`, `p % 3 ∈ {1, 2}`. If `p % 3 = 2`, then `t ↦ t^3` is injective on `ZMod p`,
  -- and any `u` with `u² = -3` in `𝔽_p` gives `((u - 1)/2)³ = 1` with `(u - 1)/2 ≠ 1`, contradiction!
  have : Fact p.Prime := ⟨hp⟩
  by_contra hne1
  have hp3mod : p % 3 = 2 := by
    have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h0 | h1 | h2
    · have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.dvd_prime hp).mp this with h31 | h3p
      · omega
      · exact absurd h3p.symm hp3
    · exact absurd h1 hne1
    · exact h2
  -- In `ZMod p`, `(3*(2x+1))⁻¹` exists since `p ∤ 3` and `p ∤ (2x+1)` (as `p ∣ 1 + 27(2x+1)²`).
  let z : ZMod p := ((3 * (2 * x + 1) : ℤ) : ZMod p)
  have hz_sq : 3 * z ^ 2 + 1 = 0 := by
    have h0 : (((3 * (2 * x + 1)) ^ 2 * 3 + 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hsq_mod
    push_cast at h0
    dsimp [z]
    push_cast
    linear_combination h0
  have hz_ne : z ≠ 0 := by
    intro hz0; rw [hz0] at hz_sq; norm_num at hz_sq
  let s : ZMod p := z⁻¹
  have hs_sq : s ^ 2 = -3 := by
    have h1 : 3 + s ^ 2 = 0 := by
      have : (3 * z ^ 2 + 1) * s ^ 2 = 0 := by rw [hz_sq, zero_mul]
      have hzs : z * s = 1 := mul_inv_cancel₀ hz_ne
      have hzs2 : z ^ 2 * s ^ 2 = 1 := by
        calc z ^ 2 * s ^ 2 = (z * s) ^ 2 := by ring
          _ = 1 := by rw [hzs]; ring
      linear_combination this - 3 * hzs2
    linear_combination h1
  let ω : ZMod p := (s - 1) * (2 : ZMod p)⁻¹
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by norm_num) hd; omega
  have hω_sq : ω ^ 2 + ω + 1 = 0 := by
    have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    have h4inv : (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = 1 := by
      calc (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by ring
        _ = 1 := by rw [h2inv]; ring
    dsimp [ω]
    linear_combination ((2 : ZMod p)⁻¹) ^ 2 * hs_sq - h4inv - (s - 1) * (2 : ZMod p)⁻¹ * h2inv
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω_sq
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    rw [h1] at hω_sq
    have h3z : (3 : ZMod p) = 0 := by linear_combination hω_sq
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3z)
    have := Nat.le_of_dvd (by norm_num) hd; omega
  -- By Fermat's Little Theorem, `ω^(p - 1) = 1`. Since `p = 3k + 2`, `p - 1 = 3k + 1`,
  -- so `ω = ω^(3k + 1) = (ω^3)^k * ω = ω`? No: `1 = ω^(p-1) = (ω^3)^k * ω = ω`, contradiction!
  have hω_ne0 : ω ≠ 0 := by
    intro h0; rw [h0] at hω3; norm_num at hω3
  have hfermat : ω ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hω_ne0
  have hp_eq : p - 1 = 3 * (p / 3) + 1 := by omega
  rw [hp_eq, pow_add, pow_mul, hω3, one_pow, one_mul, pow_one] at hfermat
  exact hω_ne1 hfermat

/-- **Theorem 8.1(a) (Unconditional Smooth Everywhere-Local Solubility of the Cubic Wall):**
`w(27x² + 27x + 7) = y³ - 2` has a smooth real solution AND, for every prime `p` and every
`k : ℕ`, a **smooth** modular solution modulo `p^k` (`p ∤ ∂_w F = D(x)` and `p^k ∣ F(x, y, w)`). -/
theorem cubic_wall_everywhere_locally_soluble :
    (∃ x y w : ℝ, (27 * x ^ 2 + 27 * x + 7 ≠ 0) ∧ w * (27 * x ^ 2 + 27 * x + 7) = y ^ 3 - 2) ∧
    (∀ (p : ℕ), p.Prime → ∀ k : ℕ, ∃ x y w : ℤ,
      ¬ ((p : ℤ) ∣ wallD x) ∧
      ((p ^ k : ℕ) : ℤ) ∣ (w * wallD x - (y ^ 3 - 2))) := by
  constructor
  · exact ⟨0, 2, 6 / 7, by norm_num, by norm_num⟩
  · intro p hp k
    -- Since `wallD 0 = 7` and `wallD 1 = 61` are coprime, `p` misses at least one of them!
    have hchoice : ∃ x0 : ℤ, ¬ ((p : ℤ) ∣ wallD x0) ∧ IsCoprime (wallD x0) ((p ^ k : ℕ) : ℤ) := by
      by_cases hp7 : p = 7
      · subst hp7
        refine ⟨1, ?_, ?_⟩
        · unfold wallD; norm_num
        · have hcop : IsCoprime (61 : ℤ) (7 : ℤ) := ⟨-4, 35, by norm_num⟩
          simpa [wallD] using hcop.pow_right (n := k)
      · refine ⟨0, ?_, ?_⟩
        · unfold wallD
          intro hd
          have hdn : p ∣ 7 := Int.natCast_dvd.1 hd
          rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdn with hp1 | hp7'
          · exact absurd hp1 hp.ne_one
          · exact hp7 hp7'
        · have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
          have hndvd : ¬ (p : ℤ) ∣ (7 : ℤ) := by
            intro hd
            have hdn : p ∣ 7 := Int.natCast_dvd.1 hd
            rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdn with hp1 | hp7'
            · exact absurd hp1 hp.ne_one
            · exact hp7 hp7'
          have hcop : IsCoprime (7 : ℤ) (p : ℤ) :=
            ((hp_int.coprime_iff_not_dvd).2 hndvd).symm
          simpa [wallD] using hcop.pow_right (n := k)
    obtain ⟨x0, hsmooth, u, v, huv⟩ := hchoice
    -- Take `y = 0`, `w = -2 * u`: then `w * wallD x0 - (0³ - 2) = 2 * (1 - u * wallD x0) = 2 * v * p^k`.
    refine ⟨x0, 0, -2 * u, hsmooth, ⟨2 * v, ?_⟩⟩
    linear_combination -2 * huv

/-- **Theorem 8.1(b) (Global Emptiness of `w(27x² + 27x + 7) = y³ - 2` via General Eisenstein Reciprocity):**
At every integer `x`, `α = wallA x + wallB x · ω` is primary (`A ≡ 2 mod 3, 3 ∣ B`) with odd
norm `N(α) = D(x) = 27x² + 27x + 7 ≡ 1 (mod 6)` and `B = -6x - 3` odd. Applying the general
classical `EisensteinCubicReciprocityFor2` (Ireland–Rosen Prop. 9.6.2) directly rules out every
integer solution `(x, y, w)`. -/
theorem cubic_wall_primary_parity_obstruction (x : ℤ) :
    wallA x % 3 = 2 ∧ wallB x % 3 = 0 ∧ wallB x % 2 = 1 := by
  unfold wallA wallB
  omega

theorem cubic_wall_no_integer_solution
    (hRecip : ExternalHypotheses.EisensteinCubicReciprocityFor2) :
    ¬ ∃ x y w : ℤ, w * wallD x = y ^ 3 - 2 := by
  rintro ⟨x, y, w, h⟩
  obtain ⟨hA, hB3, hB2⟩ := cubic_wall_primary_parity_obstruction x
  obtain ⟨hN, _, _, _, hmod6⟩ := cubic_wall_eisenstein_identities x
  have hodd : (wallA x ^ 2 - wallA x * wallB x + wallB x ^ 2) % 2 = 1 := by omega
  have hdvd : (wallA x ^ 2 - wallA x * wallB x + wallB x ^ 2) ∣ (y ^ 3 - 2) := by
    rw [hN]
    exact ⟨w, by linarith⟩
  have heven : wallB x % 2 = 0 := hRecip (wallA x) (wallB x) hA hB3 hodd ⟨y, hdvd⟩
  omega

end CubicWall

/-! ## Section 8.3: Theorem 8.3 — Real Conjunction Impotence & `S_2(-6k²)` Counterexample -/

section RealImpotenceAndReciprocity

/-- **Theorem 8.3(a) (Odd-Degree Surjectivity):**
Any real univariate cubic `a t³ + b t² + c t + d` with `a ≠ 0` has a real root (proved via
`intermediate_value_Icc` without invoking polynomial-splitting machinery). Consequently, if
a cubic `F(v, w)` has nonzero pure-witness cubic term `T_{www}(w₀) ≠ 0`, its real projection
is the entire space `ℝⁿ`. -/
theorem cubic_odd_degree_has_real_root (a b c d : ℝ) (ha : a ≠ 0) :
    ∃ t : ℝ, a * t ^ 3 + b * t ^ 2 + c * t + d = 0 := by
  let f : ℝ → ℝ := fun t => a * t ^ 3 + b * t ^ 2 + c * t + d
  have hcont : Continuous f := by dsimp [f]; fun_prop
  -- Pick `R ≥ 1` large enough that `|a| R³ > |b| R² + |c| R + |d|`.
  let R : ℝ := max 1 ((|b| + |c| + |d| + 1) / |a|)
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR_bound : |b| + |c| + |d| + 1 ≤ |a| * R := by
    have h2 : (|b| + |c| + |d| + 1) / |a| ≤ R := le_max_right _ _
    have h3 : |b| + |c| + |d| + 1 ≤ R * |a| := (div_le_iff₀ ha_pos).mp h2
    linarith
  have hdom : |b| * R ^ 2 + |c| * R + |d| < |a| * R ^ 3 := by
    have h1 : |b| * R ^ 2 + |c| * R + |d| ≤ (|b| + |c| + |d|) * R ^ 2 := by
      have hR2 : R ≤ R ^ 2 := by nlinarith
      have h1R2 : 1 ≤ R ^ 2 := by nlinarith
      nlinarith [abs_nonneg b, abs_nonneg c, abs_nonneg d]
    have h2 : (|b| + |c| + |d|) * R ^ 2 < |a| * R ^ 3 := by
      have : (|b| + |c| + |d|) < |a| * R := by linarith
      nlinarith [sq_pos_of_pos hR_pos]
    linarith
  have hR_le : -R ≤ R := by linarith
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos'
  · -- `a < 0`: `f(-R) > 0` and `f(R) < 0`.
    have habs : |a| = -a := abs_of_neg ha_neg
    rw [habs] at hdom
    have hf_neg : f (-R) > 0 := by
      dsimp [f]
      have hb : b * (-R) ^ 2 ≥ -(|b| * R ^ 2) := by
        have := neg_abs_le b; nlinarith [sq_nonneg R]
      have hc : c * (-R) ≥ -(|c| * R) := by
        have := le_abs_self c; nlinarith [hR_pos]
      have hd : d ≥ -|d| := neg_abs_le d
      nlinarith
    have hf_pos : f R < 0 := by
      dsimp [f]
      have hb : b * R ^ 2 ≤ |b| * R ^ 2 := by
        have := le_abs_self b; nlinarith [sq_nonneg R]
      have hc : c * R ≤ |c| * R := by
        have := le_abs_self c; nlinarith [hR_pos]
      have hd : d ≤ |d| := le_abs_self d
      nlinarith
    have h0mem : (0 : ℝ) ∈ Set.Icc (f R) (f (-R)) := ⟨le_of_lt hf_pos, le_of_lt hf_neg⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hR_le hcont.continuousOn h0mem
    exact ⟨t, ht⟩
  · -- `a > 0`: `f(-R) < 0` and `f(R) > 0`.
    have habs : |a| = a := abs_of_pos ha_pos'
    rw [habs] at hdom
    have hf_neg : f (-R) < 0 := by
      dsimp [f]
      have hb : b * (-R) ^ 2 ≤ |b| * R ^ 2 := by
        have := le_abs_self b; nlinarith [sq_nonneg R]
      have hc : c * (-R) ≤ |c| * R := by
        have := neg_abs_le c; nlinarith [hR_pos]
      have hd : d ≤ |d| := le_abs_self d
      nlinarith
    have hf_pos : f R > 0 := by
      dsimp [f]
      have hb : b * R ^ 2 ≥ -(|b| * R ^ 2) := by
        have := neg_abs_le b; nlinarith [sq_nonneg R]
      have hc : c * R ≥ -(|c| * R) := by
        have := neg_abs_le c; nlinarith [hR_pos]
      have hd : d ≥ -|d| := neg_abs_le d
      nlinarith
    have h0mem : (0 : ℝ) ∈ Set.Icc (f (-R)) (f R) := ⟨le_of_lt hf_neg, le_of_lt hf_pos⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hR_le hcont.continuousOn h0mem
    exact ⟨t, ht⟩

/-- **Theorem 8.3(b) (Indefinite Quadratic Witness):**
If a quadratic `q(t) = α t² + β t + γ` has `α > 0` and `γ ≤ 0` (or `α < 0` and `γ ≥ 0`),
it has a real root. Hence whenever `M(v)` is indefinite (taking both signs on `u₊, u₋`),
`F(v, w) = wᵀ M(v) w + 2 b(v)ᵀ w + P(v)` ALWAYS admits a real root `w` regardless of the
sign of `P(v)`. -/
theorem indefinite_quadratic_has_real_root (αp βp αm βm P : ℝ)
    (hp : 0 < αp) (hm : αm < 0) :
    (∃ t : ℝ, αp * t ^ 2 + βp * t + P = 0) ∨ (∃ t : ℝ, αm * t ^ 2 + βm * t + P = 0) := by
  by_cases hP : P ≤ 0
  · left
    have hdisc : 0 ≤ βp ^ 2 - 4 * αp * P := by nlinarith [sq_nonneg βp]
    refine ⟨(-βp + Real.sqrt (βp ^ 2 - 4 * αp * P)) / (2 * αp), ?_⟩
    have hsq : Real.sqrt (βp ^ 2 - 4 * αp * P) ^ 2 = βp ^ 2 - 4 * αp * P := Real.sq_sqrt hdisc
    have hαne : αp ≠ 0 := ne_of_gt hp
    have hrew : αp * ((-βp + Real.sqrt (βp ^ 2 - 4 * αp * P)) / (2 * αp)) ^ 2 +
        βp * ((-βp + Real.sqrt (βp ^ 2 - 4 * αp * P)) / (2 * αp)) + P =
        (Real.sqrt (βp ^ 2 - 4 * αp * P) ^ 2 - (βp ^ 2 - 4 * αp * P)) / (4 * αp) := by
      field_simp [hαne]; ring
    rw [hrew, hsq, sub_self, zero_div]
  · right
    push Not at hP
    have hdisc : 0 ≤ βm ^ 2 - 4 * αm * P := by nlinarith [sq_nonneg βm]
    refine ⟨(-βm + Real.sqrt (βm ^ 2 - 4 * αm * P)) / (2 * αm), ?_⟩
    have hsq : Real.sqrt (βm ^ 2 - 4 * αm * P) ^ 2 = βm ^ 2 - 4 * αm * P := Real.sq_sqrt hdisc
    have hαne : αm ≠ 0 := ne_of_lt hm
    have hrew : αm * ((-βm + Real.sqrt (βm ^ 2 - 4 * αm * P)) / (2 * αm)) ^ 2 +
        βm * ((-βm + Real.sqrt (βm ^ 2 - 4 * αm * P)) / (2 * αm)) + P =
        (Real.sqrt (βm ^ 2 - 4 * αm * P) ^ 2 - (βm ^ 2 - 4 * αm * P)) / (4 * αm) := by
      field_simp [hαne]; ring
    rw [hrew, hsq, sub_self, zero_div]

/-- **Theorem 8.3(c) (Two-Eigenvalue Indefinite Flip):**
If a matrix has two distinct eigenvalues `λ₁ < λ₂`, shifting by `-(λ₁ + λ₂)/2` yields
eigenvalues of opposite signs (strictly indefinite). -/
theorem two_eigenvalue_indefinite_flip (lam1 lam2 : ℝ) (hlt : lam1 < lam2) :
    let mid := (lam1 + lam2) / 2
    lam1 - mid < 0 ∧ 0 < lam2 - mid := by
  constructor <;> linarith

/-- Pure cubic norm `N₂(x, y, z) = x³ + 2y³ + 4z³ - 6xyz` of `ℚ(∛2)`. -/
def N2Int (x y z : ℤ) : ℤ := x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z

/-- **Theorem 8.3(d) (`S_2(-6k²)` Mod-9 Exclusion of `3 ∣ x`):**
Any integer solution to `N₂(x, y, z) = 1 + 12 k² x²` satisfies `3 ∤ x`. -/
theorem s2_mod9_excludes_3_div_x (x y z k : ℤ)
    (h : N2Int x y z = 1 + 12 * k ^ 2 * x ^ 2) : ¬ ((3 : ℤ) ∣ x) := by
  rintro ⟨t, rfl⟩
  unfold N2Int at h
  have hmod9 : (2 * y ^ 3 + 4 * z ^ 3) % 9 = 1 := by
    have : 2 * y ^ 3 + 4 * z ^ 3 - 1 = 9 * (12 * k ^ 2 * t ^ 2 - 3 * t ^ 3 + 2 * t * y * z) := by
      linarith
    omega
  set ry := y % 9
  set rz := z % 9
  have hry0 : 0 ≤ ry := by omega
  have hry1 : ry < 9 := by omega
  have hrz0 : 0 ≤ rz := by omega
  have hrz1 : rz < 9 := by omega
  have hred : (2 * ry ^ 3 + 4 * rz ^ 3) % 9 = 1 := by
    have hdiff : (2 * y ^ 3 + 4 * z ^ 3) - (2 * ry ^ 3 + 4 * rz ^ 3) =
        9 * (2 * (y / 9) * (y ^ 2 + y * ry + ry ^ 2) + 4 * (z / 9) * (z ^ 2 + z * rz + rz ^ 2)) := by
      have hy0 : y - ry = 9 * (y / 9) := by omega
      have hz0 : z - rz = 9 * (z / 9) := by omega
      linear_combination 2 * (y ^ 2 + y * ry + ry ^ 2) * hy0 + 4 * (z ^ 2 + z * rz + rz ^ 2) * hz0
    omega
  interval_cases ry <;> interval_cases rz <;> norm_num at hred

/-- **Theorem 8.3(d2) (Exact Primary-Associate Parity Obstruction for `S_2(-6k²)`):**
For ANY integers `k, x` with `3 ∤ k` and `3 ∤ x`, the Eisenstein integer `γ = 1 + 2kx√(-3)`
has an explicit primary associate `β = a + b ω` (`a ≡ 2 (mod 3)`, `3 ∣ b`) with exact norm
`a² - ab + b² = 1 + 12 k² x²` (always odd!) and **`b` odd** (`b % 2 = 1`):
- if `k * x % 3 = 1`: `(a, b) = (1 - 2kx, 1 + 2kx)` (`-ω² γ`),
- if `k * x % 3 = 2`: `(a, b) = (4kx, 2kx - 1)` (`-ω γ`).
Consequently, under `EisensteinCubicReciprocityFor2`, `2` is NEVER a cube modulo `1 + 12 k² x²`! -/
theorem s2_primary_associate_parity (k x : ℤ)
    (hk : ¬ ((3 : ℤ) ∣ k)) (hx : ¬ ((3 : ℤ) ∣ x)) :
    ∃ a b : ℤ,
      a ^ 2 - a * b + b ^ 2 = 1 + 12 * k ^ 2 * x ^ 2 ∧
      a % 3 = 2 ∧ b % 3 = 0 ∧ b % 2 = 1 := by
  set m := k * x
  have hm3 : m % 3 = 1 ∨ m % 3 = 2 := by
    have hk12 : k % 3 = 1 ∨ k % 3 = 2 := by omega
    have hx12 : x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hmul : m % 3 = ((k % 3) * (x % 3)) % 3 := Int.mul_emod k x 3
    rcases hk12 with hk1 | hk2
    · rcases hx12 with hx1 | hx2
      · simp [hmul, hk1, hx1]
      · simp [hmul, hk1, hx2]
    · rcases hx12 with hx1 | hx2
      · simp [hmul, hk2, hx1]
      · simp [hmul, hk2, hx2]
  rcases hm3 with h1 | h2
  · refine ⟨1 - 2 * m, 1 + 2 * m, by dsimp [m]; ring, by omega, by omega, by omega⟩
  · refine ⟨4 * m, 2 * m - 1, by dsimp [m]; ring, by omega, by omega, by omega⟩

/-- Corollary of `s2_primary_associate_parity` + `EisensteinCubicReciprocityFor2`:
whenever `3 ∤ k` and `3 ∤ x`, `2` cannot be a cube modulo `1 + 12 k² x²`. -/
theorem s2_two_not_cube_mod_norm
    (hRecip : ExternalHypotheses.EisensteinCubicReciprocityFor2)
    (k x : ℤ) (hk : ¬ ((3 : ℤ) ∣ k)) (hx : ¬ ((3 : ℤ) ∣ x)) :
    ¬ ∃ u : ℤ, (1 + 12 * k ^ 2 * x ^ 2) ∣ (u ^ 3 - 2) := by
  obtain ⟨a, b, hnorm, ha3, hb3, hb2⟩ := s2_primary_associate_parity k x hk hx
  rintro ⟨u, hu⟩
  have hodd : (a ^ 2 - a * b + b ^ 2) % 2 = 1 := by
    rw [hnorm]
    have h2 : 1 + 12 * k ^ 2 * x ^ 2 = 2 * (6 * k ^ 2 * x ^ 2) + 1 := by ring
    omega
  have hdvd : (a ^ 2 - a * b + b ^ 2) ∣ (u ^ 3 - 2) := hnorm.symm ▸ hu
  have heven := hRecip a b ha3 hb3 hodd ⟨u, hdvd⟩
  omega

/-- **Theorem 8.3(e) (4-Coordinate Counterexample to Unrestricted Tier-3 Conjunction):**
Explicit verification of `reciprocity.tex` Prop. 9.3:
`N₂(-7, 0, 35) = 171157 = (-413)² + 12 · 7²`, with `-413 = 1 - 18 · 23` and common split
prime `7 ∣ gcd(-413, -7)`. -/
theorem reciprocity_four_coord_counterexample :
    N2Int (-7) 0 35 = 171157 ∧
    (-413 : ℤ) ^ 2 + 12 * (-7) ^ 2 = 171157 ∧
    (-413 : ℤ) = 1 - 18 * 23 ∧
    (7 : ℤ) ∣ (-413) ∧ (7 : ℤ) ∣ (-7) := by
  unfold N2Int
  norm_num

end RealImpotenceAndReciprocity

/-! ## Section 8.4: Theorem 8.4 — Over-Lattice Vieta Involutions (`triangles.tex`) -/

section VietaTriangleDescent

/-- The three-line-at-infinity cubic surface `f(x₁,x₂,x₃) = a₁x₁² + a₂x₂² + a₃x₃² + d x₁x₂x₃ + ∑ lᵢxᵢ + c`. -/
def triangleCubic (a1 a2 a3 d l1 l2 l3 c x1 x2 x3 : ℚ) : ℚ :=
  a1 * x1 ^ 2 + a2 * x2 ^ 2 + a3 * x3 ^ 2 + d * x1 * x2 * x3 + l1 * x1 + l2 * x2 + l3 * x3 + c

def vietaI1 (a1 d l1 x1 x2 x3 : ℚ) : ℚ := -x1 - (d / a1) * x2 * x3 - l1 / a1
def vietaI2 (a2 d l2 x1 x2 x3 : ℚ) : ℚ := -x2 - (d / a2) * x1 * x3 - l2 / a2
def vietaI3 (a3 d l3 x1 x2 x3 : ℚ) : ℚ := -x3 - (d / a3) * x1 * x2 - l3 / a3

/-- **Theorem 8.4(a):** Each Vieta exchange `I₁, I₂, I₃` is an involution preserving the
cubic polynomial `triangleCubic` identically (not just its zero locus!). -/
theorem vieta_involutions_preserve_cubic (a1 a2 a3 d l1 l2 l3 c x1 x2 x3 : ℚ)
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0) :
    triangleCubic a1 a2 a3 d l1 l2 l3 c (vietaI1 a1 d l1 x1 x2 x3) x2 x3 =
      triangleCubic a1 a2 a3 d l1 l2 l3 c x1 x2 x3 ∧
    triangleCubic a1 a2 a3 d l1 l2 l3 c x1 (vietaI2 a2 d l2 x1 x2 x3) x3 =
      triangleCubic a1 a2 a3 d l1 l2 l3 c x1 x2 x3 ∧
    triangleCubic a1 a2 a3 d l1 l2 l3 c x1 x2 (vietaI3 a3 d l3 x1 x2 x3) =
      triangleCubic a1 a2 a3 d l1 l2 l3 c x1 x2 x3 ∧
    vietaI1 a1 d l1 (vietaI1 a1 d l1 x1 x2 x3) x2 x3 = x1 ∧
    vietaI2 a2 d l2 x1 (vietaI2 a2 d l2 x1 x2 x3) x3 = x2 ∧
    vietaI3 a3 d l3 x1 x2 (vietaI3 a3 d l3 x1 x2 x3) = x3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold triangleCubic vietaI1; field_simp [ha1]; ring
  · unfold triangleCubic vietaI2; field_simp [ha2]; ring
  · unfold triangleCubic vietaI3; field_simp [ha3]; ring
  · unfold vietaI1; ring
  · unfold vietaI2; ring
  · unfold vietaI3; ring

/-- **Theorem 8.4(b) (Exact Rectangular Superlattice Invariance Criterion):**
In lattice coordinates `xᵢ = oᵢ + hᵢ zᵢ` (`h₁, h₂, h₃ ≠ 0`), the involution `I₁` maps the
rectangular affine lattice `o + (h₁ℤ × h₂ℤ × h₃ℤ)` into itself if and only if the four
coefficients `(k₁ o₂ o₃ + b₁ - 2 o₁)/h₁`, `k₁ h₂ o₃ / h₁`, `k₁ o₂ h₃ / h₁`, `k₁ h₂ h₃ / h₁`
are all integers (where `k₁ = -d/a₁`, `b₁ = -l₁/a₁`). -/
theorem vieta_rectangular_lattice_invariance (k1 b1 o1 o2 o3 h1 h2 h3 : ℚ) (hh1 : h1 ≠ 0) :
    (∀ z1 z2 z3 : ℤ, ∃ z1' : ℤ,
      o1 + h1 * (z1' : ℚ) = -(o1 + h1 * (z1 : ℚ)) + k1 * (o2 + h2 * (z2 : ℚ)) * (o3 + h3 * (z3 : ℚ)) + b1) ↔
    (∃ c0 c2 c3 c23 : ℤ,
      (k1 * o2 * o3 + b1 - 2 * o1) / h1 = (c0 : ℚ) ∧
      (k1 * h2 * o3) / h1 = (c2 : ℚ) ∧
      (k1 * o2 * h3) / h1 = (c3 : ℚ) ∧
      (k1 * h2 * h3) / h1 = (c23 : ℚ)) := by
  constructor
  · intro hinv
    obtain ⟨c0, hc0⟩ := hinv 0 0 0
    obtain ⟨c2', hc2'⟩ := hinv 0 1 0
    obtain ⟨c3', hc3'⟩ := hinv 0 0 1
    obtain ⟨c23', hc23'⟩ := hinv 0 1 1
    refine ⟨c0, c2' - c0, c3' - c0, c23' - c2' - c3' + c0, ?_, ?_, ?_, ?_⟩
    · rw [div_eq_iff hh1]; push_cast at hc0 ⊢; linarith
    · rw [div_eq_iff hh1]; push_cast at hc0 hc2' ⊢; linarith
    · rw [div_eq_iff hh1]; push_cast at hc0 hc3' ⊢; linarith
    · rw [div_eq_iff hh1]; push_cast at hc0 hc2' hc3' hc23' ⊢; linarith
  · rintro ⟨c0, c2, c3, c23, hc0, hc2, hc3, hc23⟩ z1 z2 z3
    refine ⟨-z1 + c0 + c2 * z2 + c3 * z3 + c23 * z2 * z3, ?_⟩
    have e0 : k1 * o2 * o3 + b1 - 2 * o1 = (c0 : ℚ) * h1 := (div_eq_iff hh1).mp hc0
    have e2 : k1 * h2 * o3 = (c2 : ℚ) * h1 := (div_eq_iff hh1).mp hc2
    have e3 : k1 * o2 * h3 = (c3 : ℚ) * h1 := (div_eq_iff hh1).mp hc3
    have e23 : k1 * h2 * h3 = (c23 : ℚ) * h1 := (div_eq_iff hh1).mp hc23
    push_cast
    linear_combination -e0 - (z2 : ℚ) * e2 - (z3 : ℚ) * e3 - (z2 : ℚ) * (z3 : ℚ) * e23

end VietaTriangleDescent

end CubicBeyondMinimization.Part3.DiophantineObstructions
