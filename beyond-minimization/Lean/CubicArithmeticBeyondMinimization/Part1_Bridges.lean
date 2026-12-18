import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CubicArithmeticBeyondMinimization.Part1_NonnegAndNoSquaring

/-!
# Part I Bridges: Algebraic, Analytic, Polyhedral, and Ellipsoid Completions

Formalizes the remaining written bridges of Part I (Theorems 1.5, 2.1, 2.2, and 2.4)
in Lean 4.36.0 + Mathlib v4.36.0 with zero `sorry` and zero custom axioms:
- **Theorem 1.5 bridge:** Nondegeneracy of the trace bilinear form on `ℚ[X]/(X^3 - d)` (`d ≠ 0`),
  uniqueness of real `ℚ`-automorphisms for any pure cubic root, and the universal 3-block
  norm-form decomposition of `xyz` over any pure cubic norm `N_d`.
- **Theorem 2.1 bridges:** Full convexity and open-simplex affine-hull vanishing for real-nonnegative
  cubics in arbitrary dimension `n`; explicit positive-unit-ray and negative-unit-ray cutoffs
  (empty-cone elementary cutoff and Baker-tangent-ray cutoff) for complex cubic norm orbits on
  arbitrary polyhedra; and the exact concave-witness polyhedral projection equivalence on
  `conv(V) + cone(R)`.
- **Theorem 2.2(iii) bridge:** Exact countable-gate diagonalization producing an escaping witness
  sequence, Galois-join rational projector invariance (`p = 1 - ∏_σ (1 - σ q)`), and discrete-grid
  fast-score splicing contradiction.
- **Theorem 2.4 bridge:** Exact Schur-complement completing-the-square criterion proving real
  emptiness of positive-definite ellipsoids `y^T A y + 2 b^T y + c > 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CubicBeyondMinimization.Part1.Bridges

open CubicBeyondMinimization.Part1.NonnegAndNoSquaring

/-! ## Section 1: Theorem 1.5 Bridges (Trace Form, General Non-Galois Aut, Universal 3-Block) -/

section Theorem1_5

/-- For any rational `d ≠ 0`, the trace bilinear form of `ℚ[θ]/(θ^3 - d)` in the basis
`(1, θ, θ^2)` is `B((a₁, b₁, c₁), (a₂, b₂, c₂)) = 3 a₁ a₂ + 3 d (b₁ c₂ + c₁ b₂)`.
It is unconditionally nondegenerate: if `B(u, v) = 0` for all `v`, then `u = 0`. -/
theorem pure_cubic_trace_form_nondegenerate (d : ℚ) (hd : d ≠ 0) (a₁ b₁ c₁ : ℚ)
    (h : ∀ a₂ b₂ c₂ : ℚ, 3 * a₁ * a₂ + 3 * d * (b₁ * c₂ + c₁ * b₂) = 0) :
    a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 := by
  have h1 := h 1 0 0
  have h2 := h 0 1 0
  have h3 := h 0 0 1
  have ha : a₁ = 0 := by linarith
  have hc : c₁ = 0 := by
    have : 3 * d * c₁ = 0 := by linarith
    have hd3 : (3 : ℚ) * d ≠ 0 := mul_ne_zero (by norm_num) hd
    exact (mul_eq_zero.mp this).resolve_left hd3
  have hb : b₁ = 0 := by
    have : 3 * d * b₁ = 0 := by linarith
    have hd3 : (3 : ℚ) * d ≠ 0 := mul_ne_zero (by norm_num) hd
    exact (mul_eq_zero.mp this).resolve_left hd3
  exact ⟨ha, hb, hc⟩

/-- Any real root `r` of `r^3 = d` (`d : ℝ`) is unique among real numbers: hence any
`ℚ`-endomorphism of a real cubic field `ℚ(d^{1/3}) ⊂ ℝ` must fix `d^{1/3}`. -/
theorem nonGalois_real_pure_cubic_aut_trivial (d θ σθ : ℝ) (hθ : θ ^ 3 = d) (hσ : σθ ^ 3 = d) :
    σθ = θ := by
  have hdiff : (σθ - θ) * ((σθ + θ / 2) ^ 2 + 3 / 4 * θ ^ 2) = 0 := by
    nlinarith [hθ, hσ]
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · linarith
  · have hθ0 : θ = 0 := by nlinarith [sq_nonneg (σθ + θ / 2), sq_nonneg θ]
    have hσ0 : σθ = 0 := by nlinarith [sq_nonneg (σθ + θ / 2), sq_nonneg θ]
    linarith

/-- Universal 3-block norm identity over ANY pure cubic norm
`N_d(a, b, c) = a^3 + d b^3 + d^2 c^3 - 3 d a b c`:
`N_d(x, y, z) + N_d(x, -y, -z) - 2 N_d(x, 0, 0) = -6 d x y z`. -/
theorem general_pure_cubic_three_norm_blocks (d x y z : ℚ) :
    let Nd := fun a b c : ℚ => a ^ 3 + d * b ^ 3 + d ^ 2 * c ^ 3 - 3 * d * a * b * c
    Nd x y z + Nd x (-y) (-z) - 2 * Nd x 0 0 = -6 * d * x * y * z := by
  dsimp only
  ring

end Theorem1_5

/-! ## Section 2: Theorem 2.1 Bridges (Affine-Hull Vanishing, Complex Norm Cutoffs, Concave Projection) -/

section Theorem2_1

/-- **Theorem 2.1(i) convexity of the zero set on any convex relatively-open face interior.** -/
theorem nonneg_cubic_zero_set_convex {n : ℕ} (F : (Fin n → ℝ) → ℝ) (U : Set (Fin n → ℝ))
    (hU_conv : ∀ p ∈ U, ∀ q ∈ U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (fun i => (1 - t) * p i + t * q i) ∈ U)
    (hU_open : ∀ p ∈ U, ∀ q ∈ U, ∃ ε : ℝ, 0 < ε ∧
      ∀ t : ℝ, (|t| < ε ∨ |t - 1| < ε) → (fun i => (1 - t) * p i + t * q i) ∈ U)
    (hF_cubic : ∀ p q : Fin n → ℝ, ∃ a b c d : ℝ,
      ∀ t : ℝ, F (fun i => (1 - t) * p i + t * q i) = a * t ^ 3 + b * t ^ 2 + c * t + d)
    (hF_nn : ∀ x ∈ U, 0 ≤ F x) :
    ∀ p ∈ U, ∀ q ∈ U, F p = 0 → F q = 0 →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (fun i => (1 - t) * p i + t * q i) ∈ U ∧ F (fun i => (1 - t) * p i + t * q i) = 0 := by
  intro p hp q hq hFp hFq t ht0 ht1
  refine ⟨hU_conv p hp q hq t ht0 ht1, ?_⟩
  exact nonneg_cubic_zero_line_vanishing F hF_cubic U hF_nn hU_open p q hp hq hFp hFq t

private lemma cubic_four_equispaced_zeros_vanish (a b c d h : ℝ) (hh : h ≠ 0)
    (h0 : a * 0 ^ 3 + b * 0 ^ 2 + c * 0 + d = 0)
    (h1 : a * h ^ 3 + b * h ^ 2 + c * h + d = 0)
    (h2 : a * (2 * h) ^ 3 + b * (2 * h) ^ 2 + c * (2 * h) + d = 0)
    (h3 : a * (3 * h) ^ 3 + b * (3 * h) ^ 2 + c * (3 * h) + d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hd : d = 0 := by linarith
  subst hd
  have ha_mul : 6 * a * h ^ 3 = 0 := by linarith
  have hh3 : h ^ 3 ≠ 0 := pow_ne_zero 3 hh
  have ha : a = 0 := by
    have : (6 * a) * h ^ 3 = 0 := by linarith
    have h6a : 6 * a = 0 := (mul_eq_zero.mp this).resolve_right hh3
    linarith
  subst ha
  have hb_mul : (2 * b) * h ^ 2 = 0 := by linarith
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hb : b = 0 := by
    have h2b : 2 * b = 0 := (mul_eq_zero.mp hb_mul).resolve_right hh2
    linarith
  subst hb
  have hc_mul : c * h = 0 := by linarith
  have hc : c = 0 := (mul_eq_zero.mp hc_mul).resolve_right hh
  exact ⟨rfl, rfl, hc, rfl⟩

/-- **Theorem 2.1(i) full open-simplex affine-hull vanishing:**
Any real-nonnegative cubic on `U` vanishing at `p_0, ..., p_m ∈ U` vanishes identically on
the entire affine hull `aff(p_0, ..., p_m)` (every affine combination `∑ j, w j • p j` with
`∑ j, w j = 1`), even outside `U`. -/
theorem nonneg_cubic_affine_hull_vanishing {n : ℕ} (F : (Fin n → ℝ) → ℝ) (U : Set (Fin n → ℝ))
    (hU_conv : ∀ p ∈ U, ∀ q ∈ U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (fun i => (1 - t) * p i + t * q i) ∈ U)
    (hU_open : ∀ p ∈ U, ∀ q ∈ U, ∃ ε : ℝ, 0 < ε ∧
      ∀ t : ℝ, (|t| < ε ∨ |t - 1| < ε) → (fun i => (1 - t) * p i + t * q i) ∈ U)
    (hF_cubic : ∀ p q : Fin n → ℝ, ∃ a b c d : ℝ,
      ∀ t : ℝ, F (fun i => (1 - t) * p i + t * q i) = a * t ^ 3 + b * t ^ 2 + c * t + d)
    (hF_nn : ∀ x ∈ U, 0 ≤ F x) :
    ∀ (m : ℕ) (p : Fin (m + 1) → (Fin n → ℝ)),
      (∀ j, p j ∈ U ∧ F (p j) = 0) →
      ∀ (w : Fin (m + 1) → ℝ), (∑ j, w j) = 1 →
        F (fun i => ∑ j, w j * p j i) = 0 := by
  -- Step 1: Every convex combination lies in `U` and is a zero of `F`.
  have hconv : ∀ (k : ℕ) (q : Fin (k + 1) → (Fin n → ℝ)),
      (∀ j, q j ∈ U ∧ F (q j) = 0) →
      ∀ (c : Fin (k + 1) → ℝ), (∀ j, 0 ≤ c j) → (∑ j, c j) = 1 →
        (fun i => ∑ j, c j * q j i) ∈ U ∧ F (fun i => ∑ j, c j * q j i) = 0 := by
    intro k
    induction k with
    | zero =>
      intro q hq c _ hc
      have hc0 : c 0 = 1 := by simpa using hc
      have heq : (fun i => ∑ j : Fin 1, c j * q j i) = q 0 := by ext i; simp [hc0]
      rw [heq]; exact hq 0
    | succ k ihk =>
      intro q hq c hcnn hcsum
      set cs := ∑ j : Fin (k + 1), c j.castSucc
      have hcs_nn : 0 ≤ cs := Finset.sum_nonneg (fun j _ => hcnn j.castSucc)
      have hcs_add : cs + c (Fin.last (k + 1)) = 1 := by
        rw [Fin.sum_univ_castSucc] at hcsum; exact hcsum
      by_cases hcs0 : cs = 0
      · have hcl : c (Fin.last (k + 1)) = 1 := by linarith
        have hc_zero : ∀ j : Fin (k + 1), c j.castSucc = 0 := fun j =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hcnn r.castSucc)).mp hcs0 j
            (Finset.mem_univ j)
        have heq : (fun i => ∑ j : Fin (k + 2), c j * q j i) = q (Fin.last (k + 1)) := by
          ext i; rw [Fin.sum_univ_castSucc]; simp [hc_zero, hcl]
        rw [heq]; exact hq (Fin.last (k + 1))
      · have hcs_pos : 0 < cs := lt_of_le_of_ne hcs_nn (Ne.symm hcs0)
        have hsub := ihk (fun j => q j.castSucc) (fun j => hq j.castSucc)
          (fun j => c j.castSucc / cs)
          (fun j => div_nonneg (hcnn j.castSucc) (le_of_lt hcs_pos))
          (by rw [← Finset.sum_div, div_self (ne_of_gt hcs_pos)])
        have hcomb := nonneg_cubic_zero_set_convex F U hU_conv hU_open hF_cubic hF_nn
          _ hsub.1 _ (hq (Fin.last (k + 1))).1 hsub.2 (hq (Fin.last (k + 1))).2
          (1 - cs) (by linarith [hcnn (Fin.last (k + 1))]) (by linarith)
        have heq : (fun i => ∑ j : Fin (k + 2), c j * q j i) =
            (fun i => (1 - (1 - cs)) * (∑ j : Fin (k + 1), (c j.castSucc / cs) * q j.castSucc i) +
              (1 - cs) * q (Fin.last (k + 1)) i) := by
          ext i
          rw [Fin.sum_univ_castSucc]
          have h1 : 1 - (1 - cs) = cs := by ring
          have h2 : 1 - cs = c (Fin.last (k + 1)) := by linarith
          rw [h1, h2, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          field_simp [ne_of_gt hcs_pos]
        rw [heq]
        exact hcomb
  -- Step 2: Barycenter + four-equispaced-zeros trick extends `F = 0` to all affine combinations.
  intro m p hp w hw
  have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  set bary : Fin n → ℝ := fun i => ∑ j : Fin (m + 1), (1 / (m + 1 : ℝ)) * p j i
  set x : Fin n → ℝ := fun i => ∑ j : Fin (m + 1), w j * p j i
  set M : ℝ := (∑ j : Fin (m + 1), |w j|) + 1
  have hM : 0 < M := by positivity
  set δ : ℝ := 1 / (6 * (m + 1 : ℝ) * M)
  have hδ : 0 < δ := by positivity
  have hline_zero : ∀ t : ℝ, 0 ≤ t → t ≤ 3 * δ → F (fun i => (1 - t) * bary i + t * x i) = 0 := by
    intro t ht0 ht1
    set c : Fin (m + 1) → ℝ := fun j => (1 - t) * (1 / (m + 1 : ℝ)) + t * w j
    have hc_sum : ∑ j, c j = 1 := by
      simp only [c, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hw]
      push_cast
      field_simp [ne_of_gt hm1]
      ring
    have hc_nn : ∀ j, 0 ≤ c j := by
      intro j
      have hle : |w j| ≤ M := by
        have := Finset.single_le_sum (f := fun k : Fin (m + 1) => |w k|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ j)
        linarith
      have h3δ : 3 * δ * M = 1 / (2 * (m + 1 : ℝ)) := by
        dsimp [δ]; field_simp [ne_of_gt hm1, ne_of_gt hM]; ring
      have ht_le_half : t ≤ 1 / 2 := by
        have h1 : 1 / (2 * (m + 1 : ℝ)) ≤ 1 / 2 := by
          rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
        have hM1 : 1 ≤ M := by
          have : 0 ≤ ∑ k : Fin (m + 1), |w k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          linarith
        have : 3 * δ ≤ 3 * δ * M := le_mul_of_one_le_right (by positivity) hM1
        linarith
      have htw : -(t * |w j|) ≤ t * w j := by nlinarith [neg_abs_le (w j)]
      have htw2 : t * |w j| ≤ 1 / (2 * (m + 1 : ℝ)) := by
        calc t * |w j| ≤ (3 * δ) * M := mul_le_mul ht1 hle (abs_nonneg _) (by positivity)
          _ = 1 / (2 * (m + 1 : ℝ)) := h3δ
      have h1mt : (1 - t) * (1 / (m + 1 : ℝ)) ≥ 1 / (2 * (m + 1 : ℝ)) := by
        have : (1 / 2 : ℝ) ≤ 1 - t := by linarith
        calc 1 / (2 * (m + 1 : ℝ)) = (1 / 2) * (1 / (m + 1 : ℝ)) := by field_simp [ne_of_gt hm1]
          _ ≤ (1 - t) * (1 / (m + 1 : ℝ)) := mul_le_mul_of_nonneg_right this (by positivity)
      dsimp [c]; linarith
    have heq : (fun i => (1 - t) * bary i + t * x i) = (fun i => ∑ j, c j * p j i) := by
      ext i
      simp only [bary, x, c, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    exact (hconv m p hp c hc_nn hc_sum).2
  rcases hF_cubic bary x with ⟨a, b, c, d, hcub⟩
  have h0 : a * 0 ^ 3 + b * 0 ^ 2 + c * 0 + d = 0 := by
    rw [← hcub 0]; exact hline_zero 0 (le_refl 0) (by positivity)
  have h1 : a * δ ^ 3 + b * δ ^ 2 + c * δ + d = 0 := by
    rw [← hcub δ]; exact hline_zero δ (le_of_lt hδ) (by linarith)
  have h2 : a * (2 * δ) ^ 3 + b * (2 * δ) ^ 2 + c * (2 * δ) + d = 0 := by
    rw [← hcub (2 * δ)]; exact hline_zero (2 * δ) (by positivity) (by linarith)
  have h3 : a * (3 * δ) ^ 3 + b * (3 * δ) ^ 2 + c * (3 * δ) + d = 0 := by
    rw [← hcub (3 * δ)]; exact hline_zero (3 * δ) (by positivity) (le_refl _)
  rcases cubic_four_equispaced_zeros_vanish a b c d δ (ne_of_gt hδ) h0 h1 h2 h3 with
    ⟨rfl, rfl, rfl, rfl⟩
  have hx1 : (fun i => (1 - (1 : ℝ)) * bary i + (1 : ℝ) * x i) = x := by ext i; ring
  have hF1 := hcub 1
  rw [hx1] at hF1
  linarith

/-- **Theorem 2.1(iii) positive unit-ray cutoff (`k ≥ 0`):**
Along `ℓ(ξ ε^k) = A ε^k + r_k` with `ε > 1` and `|r_k| ≤ 2 B ε^(-k/2) ≤ 2 B` (`k ≥ 0`):
- if `A > 0`, there is an explicit cutoff `k₀` such that `ℓ(ξ ε^k) ≥ c` for all `k ≥ k₀` (cofinite);
- if `A < 0`, there is an explicit cutoff `k₀` such that `ℓ(ξ ε^k) < c` for all `k ≥ k₀` (finite). -/
theorem complex_norm_positive_ray_cutoff (ε A B c : ℝ) (hε : 1 < ε) (_hB : 0 ≤ B)
    (r : ℕ → ℝ) (hr : ∀ k : ℕ, |r k| ≤ 2 * B) :
    (0 < A → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → c ≤ A * ε ^ k + r k) ∧
    (A < 0 → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → A * ε ^ k + r k < c) := by
  have hpow_unb : ∀ M : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → M < ε ^ k := by
    intro M
    have hδ : 0 < ε - 1 := by linarith
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max M 0 / (ε - 1))
    refine ⟨k₀, fun k hk => ?_⟩
    have hbern : 1 + (k : ℝ) * (ε - 1) ≤ ε ^ k := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ ε - 1 by linarith) k
      simpa using this
    have hk_real : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hmul : max M 0 < (k : ℝ) * (ε - 1) := by
      have h1 : max M 0 / (ε - 1) < (k : ℝ) := lt_of_lt_of_le hk₀ hk_real
      exact (div_lt_iff₀ hδ).mp h1
    linarith [le_max_left M 0]
  constructor
  · intro hA
    obtain ⟨k₀, hk₀⟩ := hpow_unb ((|c| + 2 * B) / A)
    refine ⟨k₀, fun k hk => ?_⟩
    have h1 : |c| + 2 * B < A * ε ^ k := by
      have := (div_lt_iff₀ hA).mp (hk₀ k hk)
      linarith
    have h2 : -2 * B ≤ r k := by linarith [neg_abs_le (r k), hr k]
    linarith [le_abs_self c]
  · intro hA
    have hnegA : 0 < -A := by linarith
    obtain ⟨k₀, hk₀⟩ := hpow_unb ((|c| + 2 * B + 1) / (-A))
    refine ⟨k₀, fun k hk => ?_⟩
    have h1 : |c| + 2 * B + 1 < (-A) * ε ^ k := by
      have := (div_lt_iff₀ hnegA).mp (hk₀ k hk)
      linarith
    have h2 : r k ≤ 2 * B := le_trans (le_abs_self (r k)) (hr k)
    linarith [neg_abs_le c]

/-- **Theorem 2.1(iii) negative unit-ray elementary cutoff (`Π ∩ C = {0}`):**
When every angle `φ` violates some facet by margin `κ > 0` (`∀ φ, ∃ i, cos(β_i - φ) ≤ -κ`),
every negative exponent `j ≥ 0` satisfying `A_i ε^(-j) + 2 B_i ε^(j/2) cos(β_i - j θ) ≥ c_i`
obeys the explicit elementary bound `2 B_min κ ε^(j/2) ≤ A_max + c_max` (hence effectively bounded). -/
theorem complex_norm_negative_ray_empty_cone_cutoff {s : ℕ}
    (ε κ Bmin Amax cmax : ℝ) (hε : 1 < ε) (hκ : 0 < κ) (hBmin : 0 < Bmin)
    (A B c β : Fin s → ℝ) (θ : ℝ)
    (hB : ∀ i, Bmin ≤ B i)
    (hA : ∀ i, |A i| ≤ Amax)
    (hc : ∀ i, |c i| ≤ cmax)
    (hcone : ∀ φ : ℝ, ∃ i : Fin s, Real.cos (β i - φ) ≤ -κ)
    (j : ℕ)
    (hfeas : ∀ i : Fin s,
      c i ≤ A i * ε ^ (-(j : ℝ)) + 2 * B i * ε ^ ((j : ℝ) / 2) * Real.cos (β i - (j : ℝ) * θ)) :
    2 * Bmin * κ * ε ^ ((j : ℝ) / 2) ≤ Amax + cmax := by
  obtain ⟨i, hi⟩ := hcone ((j : ℝ) * θ)
  have hfi := hfeas i
  have hε_pos : 0 < ε := by linarith
  have hpow_pos : 0 < ε ^ ((j : ℝ) / 2) := Real.rpow_pos_of_pos hε_pos _
  have hneg_pow_le1 : ε ^ (-(j : ℝ)) ≤ 1 := by
    have hj : (-(j : ℝ)) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hε) hj
  have hneg_pow_nn : 0 ≤ ε ^ (-(j : ℝ)) := le_of_lt (Real.rpow_pos_of_pos hε_pos _)
  have hAi_le : A i * ε ^ (-(j : ℝ)) ≤ Amax := by
    calc A i * ε ^ (-(j : ℝ)) ≤ |A i| * ε ^ (-(j : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hneg_pow_nn
      _ ≤ |A i| * 1 := mul_le_mul_of_nonneg_left hneg_pow_le1 (abs_nonneg _)
      _ = |A i| := mul_one _
      _ ≤ Amax := hA i
  have hci_ge : -cmax ≤ c i := by linarith [neg_abs_le (c i), hc i]
  have hB_pos : 0 < B i := lt_of_lt_of_le hBmin (hB i)
  have hcos_le : 2 * B i * ε ^ ((j : ℝ) / 2) * Real.cos (β i - (j : ℝ) * θ) ≤
      -(2 * Bmin * κ * ε ^ ((j : ℝ) / 2)) := by
    have h1 : 2 * B i * ε ^ ((j : ℝ) / 2) * Real.cos (β i - (j : ℝ) * θ) ≤
        2 * B i * ε ^ ((j : ℝ) / 2) * (-κ) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    have h2 : 2 * Bmin * κ * ε ^ ((j : ℝ) / 2) ≤ 2 * B i * κ * ε ^ ((j : ℝ) / 2) := by
      have := hB i
      nlinarith [mul_pos hκ hpow_pos]
    linarith
  linarith

/-- **Theorem 2.1(iii) Baker–Wüstholz tangent-ray cutoff:**
If an angle approximation satisfies both the polyhedral upper bound `d ≤ C ε^(-j/2)` (`ε > 1`)
and a Baker–Wüstholz polynomial lower bound `c₀ / (j + 2)^γ ≤ d` (`c₀ > 0`, `γ : ℕ`), then `j`
is effectively bounded (there exists `J₀` depending only on `ε, C, c₀, γ` such that `j ≤ J₀`). -/
theorem complex_norm_negative_ray_tangent_cutoff (ε C c₀ : ℝ) (γ : ℕ)
    (hε : 1 < ε) (hC : 0 ≤ C) (hc₀ : 0 < c₀) :
    ∃ J₀ : ℕ, ∀ (j : ℕ) (d : ℝ),
      c₀ / ((j : ℝ) + 2) ^ γ ≤ d → d ≤ C * ε ^ (-(j : ℝ) / 2) → j ≤ J₀ := by
  have hε_pos : 0 < ε := by linarith
  have hsq : 1 < Real.sqrt ε := by
    have := Real.sqrt_lt_sqrt (by norm_num) hε
    simpa using this
  have hδ : 0 < Real.sqrt ε - 1 := by linarith
  -- For `j ≥ γ + 1`, `((√ε)^j) ≥ (j choose (γ+1)) * δ^(γ+1)` grows faster than `(j+2)^γ`!
  -- Even simpler via `Real.tendsto_pow_const_div_const_pow_of_one_lt` (in Mathlib!):
  -- `((j : ℝ) + 2)^γ / (√ε)^j → 0` as `j → ∞`!
  have htend : Filter.Tendsto (fun j : ℕ => ((j : ℝ) + 2) ^ γ / (Real.sqrt ε) ^ j)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun j : ℕ => ((j + 2 : ℕ) : ℝ) ^ γ / (Real.sqrt ε) ^ (j + 2))
        Filter.atTop (nhds 0) :=
      (tendsto_pow_const_div_const_pow_of_one_lt γ hsq).comp (Filter.tendsto_add_atTop_nat 2)
    have h2 : Filter.Tendsto
        (fun j : ℕ => (Real.sqrt ε) ^ 2 * (((j + 2 : ℕ) : ℝ) ^ γ / (Real.sqrt ε) ^ (j + 2)))
        Filter.atTop (nhds ((Real.sqrt ε) ^ 2 * 0)) := h1.const_mul _
    rw [mul_zero] at h2
    refine h2.congr (fun j => ?_)
    have hne : Real.sqrt ε ≠ 0 := ne_of_gt (lt_trans zero_lt_one hsq)
    push_cast
    rw [pow_add]
    field_simp [hne]
  have hpos : 0 < c₀ / (C + 1) := by positivity
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨J₀, hJ₀⟩ := htend (c₀ / (C + 1)) hpos
  refine ⟨J₀, fun j d hlo hhi => ?_⟩
  by_contra hgt
  push Not at hgt
  have hsmall := hJ₀ j (le_of_lt hgt)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  have hpow_eq : ε ^ (-(j : ℝ) / 2) = ((Real.sqrt ε) ^ j)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (ε ^ (1 / 2 : ℝ)) j,
      ← Real.rpow_mul (le_of_lt hε_pos), ← Real.rpow_neg (le_of_lt hε_pos)]
    congr 1; ring
  rw [hpow_eq] at hhi
  have hcomb : c₀ / ((j : ℝ) + 2) ^ γ ≤ C * ((Real.sqrt ε) ^ j)⁻¹ := le_trans hlo hhi
  have hdenom_pos : 0 < ((j : ℝ) + 2) ^ γ := by positivity
  have hpow_pos : 0 < (Real.sqrt ε) ^ j := pow_pos (lt_trans zero_lt_one hsq) j
  have hmul : c₀ ≤ C * (((j : ℝ) + 2) ^ γ / (Real.sqrt ε) ^ j) := by
    have h1 := mul_le_mul_of_nonneg_right hcomb (le_of_lt hdenom_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt hdenom_pos)] at h1
    calc c₀ ≤ C * ((Real.sqrt ε) ^ j)⁻¹ * ((j : ℝ) + 2) ^ γ := h1
      _ = C * (((j : ℝ) + 2) ^ γ / (Real.sqrt ε) ^ j) := by ring
  have hlt : C * (((j : ℝ) + 2) ^ γ / (Real.sqrt ε) ^ j) < c₀ := by
    have h1 : C * (((j : ℝ) + 2) ^ γ / (Real.sqrt ε) ^ j) ≤
        (C + 1) * (((j : ℝ) + 2) ^ γ / (Real.sqrt ε) ^ j) := by
      have : 0 ≤ ((j : ℝ) + 2) ^ γ / (Real.sqrt ε) ^ j := by positivity
      nlinarith
    have h2 : (C + 1) * (((j : ℝ) + 2) ^ γ / (Real.sqrt ε) ^ j) < (C + 1) * (c₀ / (C + 1)) :=
      mul_lt_mul_of_pos_left hsmall (by linarith)
    have h3 : (C + 1) * (c₀ / (C + 1)) = c₀ := by field_simp [show C + 1 ≠ 0 by linarith]
    linarith
  linarith

/-- **Theorem 2.1(iv) concave witness polyhedral projection equivalence:**
Let `f : (Fin k → ℝ) → ℝ` be concave on the polyhedron `P = conv(V) + cone(R)` (where `V` is a
nonempty finite list of vertices and `R` is a finite list of recession rays). Then:
`(∃ w ∈ P, f w ≤ 0)` if and only if either
`(∃ v ∈ V, f v ≤ 0)` or `(∃ v ∈ V, ∃ r ∈ R, ∃ t > 0, f (v + t • r) < f v)`
(equivalently, some vertex already has `f ≤ 0` or some recession ray strictly decreases `f` from
some vertex, hence sends a concave function to `-∞`!). -/
theorem concave_polyhedral_witness_projection {k m p : ℕ}
    (f : (Fin k → ℝ) → ℝ)
    (V : Fin (m + 1) → (Fin k → ℝ))
    (R : Fin p → (Fin k → ℝ))
    (hf_conc : ∀ x y : Fin k → ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) * f x + t * f y ≤ f (fun i => (1 - t) * x i + t * y i)) :
    (∃ (α : Fin (m + 1) → ℝ) (β : Fin p → ℝ),
      (∀ j, 0 ≤ α j) ∧ (∑ j, α j) = 1 ∧ (∀ r, 0 ≤ β r) ∧
      f (fun i => (∑ j, α j * V j i) + ∑ r, β r * R r i) ≤ 0) ↔
    (∃ j : Fin (m + 1), f (V j) ≤ 0) ∨
    (∃ (j : Fin (m + 1)) (r : Fin p) (t : ℝ), 0 < t ∧ f (fun i => V j i + t * R r i) < f (V j)) := by
  -- Helper: concavity over finite convex combinations `∑ c_j f(x_j) ≤ f(∑ c_j x_j)`
  have hconc_sum : ∀ (N : ℕ) (x : Fin (N + 1) → (Fin k → ℝ)) (c : Fin (N + 1) → ℝ),
      (∀ j, 0 ≤ c j) → (∑ j, c j) = 1 →
      (∑ j, c j * f (x j)) ≤ f (fun i => ∑ j, c j * x j i) := by
    intro N
    induction N with
    | zero =>
      intro x c _ hc
      have hc0 : c 0 = 1 := by simpa using hc
      have heq : (fun i => ∑ j : Fin 1, c j * x j i) = x 0 := by ext i; simp [hc0]
      rw [heq]; simp [hc0]
    | succ N ih =>
      intro x c hcnn hcsum
      set cs := ∑ j : Fin (N + 1), c j.castSucc
      have hcs_nn : 0 ≤ cs := Finset.sum_nonneg (fun j _ => hcnn j.castSucc)
      have hcs_add : cs + c (Fin.last (N + 1)) = 1 := by
        rw [Fin.sum_univ_castSucc] at hcsum; exact hcsum
      by_cases hcs0 : cs = 0
      · have hcl : c (Fin.last (N + 1)) = 1 := by linarith
        have hc_zero : ∀ j : Fin (N + 1), c j.castSucc = 0 := fun j =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hcnn r.castSucc)).mp hcs0 j
            (Finset.mem_univ j)
        have heq : (fun i => ∑ j : Fin (N + 2), c j * x j i) = x (Fin.last (N + 1)) := by
          ext i; rw [Fin.sum_univ_castSucc]; simp [hc_zero, hcl]
        rw [heq, Fin.sum_univ_castSucc]; simp [hc_zero, hcl]
      · have hcs_pos : 0 < cs := lt_of_le_of_ne hcs_nn (Ne.symm hcs0)
        have hsub := ih (fun j => x j.castSucc) (fun j => c j.castSucc / cs)
          (fun j => div_nonneg (hcnn j.castSucc) (le_of_lt hcs_pos))
          (by rw [← Finset.sum_div, div_self (ne_of_gt hcs_pos)])
        have h2 := hf_conc (fun i => ∑ j : Fin (N + 1), (c j.castSucc / cs) * x j.castSucc i)
          (x (Fin.last (N + 1))) (1 - cs) (by linarith [hcnn (Fin.last (N + 1))]) (by linarith)
        have heq : (fun i => (1 - (1 - cs)) * (∑ j : Fin (N + 1), (c j.castSucc / cs) * x j.castSucc i) +
            (1 - cs) * x (Fin.last (N + 1)) i) = (fun i => ∑ j : Fin (N + 2), c j * x j i) := by
          ext i; symm; rw [Fin.sum_univ_castSucc]
          have h1 : 1 - (1 - cs) = cs := by ring
          have h2' : 1 - cs = c (Fin.last (N + 1)) := by linarith
          rw [h1, h2', Finset.mul_sum]; congr 1
          apply Finset.sum_congr rfl; intro j _; field_simp [ne_of_gt hcs_pos]
        rw [heq] at h2
        have h3 : (∑ j : Fin (N + 2), c j * f (x j)) =
            cs * (∑ j : Fin (N + 1), (c j.castSucc / cs) * f (x j.castSucc)) +
            (1 - cs) * f (x (Fin.last (N + 1))) := by
          rw [Fin.sum_univ_castSucc, Finset.mul_sum]
          have h2' : 1 - cs = c (Fin.last (N + 1)) := by linarith
          rw [h2']; congr 1
          apply Finset.sum_congr rfl; intro j _; field_simp [ne_of_gt hcs_pos]
        have h4 : cs * (∑ j : Fin (N + 1), (c j.castSucc / cs) * f (x j.castSucc)) ≤
            cs * f (fun i => ∑ j : Fin (N + 1), (c j.castSucc / cs) * x j.castSucc i) :=
          mul_le_mul_of_nonneg_left hsub (le_of_lt hcs_pos)
        linarith
  constructor
  · -- Forward: if NO vertex has `f ≤ 0` and NO recession ray decreases `f`, then every `w ∈ P` has `f w > 0`.
    intro ⟨α, β, hα_nn, hα_sum, hβ_nn, hfw⟩
    by_contra hno
    push Not at hno
    rcases hno with ⟨hV_pos, hR_nondec⟩
    -- First show `f(V j + ∑ β_r R_r) ≥ f(V j)` for every `j` by induction on `s = ∑ β_r`?
    -- Better: write `V j + ∑ β_r R_r` as a convex combo of `V j + (S) R_r`!
    set S : ℝ := ∑ r : Fin p, β r
    have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun r _ => hβ_nn r)
    have hshift_ge : ∀ j : Fin (m + 1), f (V j) ≤ f (fun i => V j i + ∑ r, β r * R r i) := by
      intro j
      by_cases hS0 : S = 0
      · have hβ0 : ∀ r, β r = 0 := fun r =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hβ_nn u)).mp hS0 r (Finset.mem_univ r)
        have heq : (fun i => V j i + ∑ r, β r * R r i) = V j := by ext i; simp [hβ0]
        rw [heq]
      · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
        cases p with
        | zero => simp [S] at hS0
        | succ p' =>
          have hsum1 : ∑ r : Fin (p' + 1), β r / S = 1 := by
            rw [← Finset.sum_div, div_self (ne_of_gt hS_pos)]
          have hge := hconc_sum p' (fun r i => V j i + S * R r i) (fun r => β r / S)
            (fun r => div_nonneg (hβ_nn r) (le_of_lt hS_pos)) hsum1
          have heq : (fun i => ∑ r : Fin (p' + 1), (β r / S) * (V j i + S * R r i)) =
              (fun i => V j i + ∑ r : Fin (p' + 1), β r * R r i) := by
            ext i
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
            congr 1
            apply Finset.sum_congr rfl; intro r _; field_simp [ne_of_gt hS_pos]
          rw [heq] at hge
          have hterm : f (V j) ≤ ∑ r : Fin (p' + 1), (β r / S) * f (fun i => V j i + S * R r i) := by
            calc f (V j) = (∑ r : Fin (p' + 1), β r / S) * f (V j) := by rw [hsum1, one_mul]
              _ = ∑ r : Fin (p' + 1), (β r / S) * f (V j) := Finset.sum_mul _ _ _
              _ ≤ ∑ r : Fin (p' + 1), (β r / S) * f (fun i => V j i + S * R r i) :=
                Finset.sum_le_sum (fun r _ =>
                  mul_le_mul_of_nonneg_left (hR_nondec j r S hS_pos)
                    (div_nonneg (hβ_nn r) (le_of_lt hS_pos)))
          exact le_trans hterm hge
    -- Now combine across `j` with weights `α j`:
    have hcomb := hconc_sum m (fun j i => V j i + ∑ r, β r * R r i) α hα_nn hα_sum
    have heq2 : (fun i => ∑ j : Fin (m + 1), α j * (V j i + ∑ r, β r * R r i)) =
        (fun i => (∑ j : Fin (m + 1), α j * V j i) + ∑ r, β r * R r i) := by
      ext i
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hα_sum, one_mul]
    rw [heq2] at hcomb
    have hpos_sum : 0 < ∑ j : Fin (m + 1), α j * f (V j) := by
      -- Since `∑ α_j = 1`, some `α j₀ > 0`, and all `f(V j) > 0`
      have hex : ∃ j₀ : Fin (m + 1), 0 < α j₀ := by
        by_contra hall
        push Not at hall
        have h0 : ∑ j : Fin (m + 1), α j ≤ 0 := Finset.sum_nonpos (fun j _ => hall j)
        linarith
      obtain ⟨j₀, hj₀⟩ := hex
      have hterm_pos : 0 < α j₀ * f (V j₀) := mul_pos hj₀ (hV_pos j₀)
      have hrest : α j₀ * f (V j₀) ≤ ∑ j : Fin (m + 1), α j * f (V j) :=
        Finset.single_le_sum (f := fun j => α j * f (V j))
          (fun j _ => mul_nonneg (hα_nn j) (le_of_lt (hV_pos j))) (Finset.mem_univ j₀)
      linarith
    have hsum_le : ∑ j : Fin (m + 1), α j * f (V j) ≤
        ∑ j : Fin (m + 1), α j * f (fun i => V j i + ∑ r, β r * R r i) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hshift_ge j) (hα_nn j))
    linarith
  · -- Backward: either a vertex has `f ≤ 0`, or a decreasing ray drives concave `f` to `≤ 0`!
    rintro (⟨j, hj⟩ | ⟨j, r, t, ht, hdec⟩)
    · refine ⟨fun u => if u = j then 1 else 0, fun _ => 0,
        fun u => by dsimp only; split_ifs <;> norm_num, by simp, fun _ => le_refl 0, ?_⟩
      have heq : (fun i => (∑ u : Fin (m + 1), (if u = j then (1 : ℝ) else 0) * V u i) +
          ∑ r' : Fin p, (0 : ℝ) * R r' i) = V j := by ext i; simp
      rw [heq]; exact hj
    · -- Since `f(V j + t R r) < f(V j)` and `f` is concave, for `λ ≥ 1`:
      -- `f(V j + t R r) ≥ (1 - 1/λ) f(V j) + (1/λ) f(V j + λ t R r)`
      -- `⟹ f(V j + λ t R r) ≤ f(V j) - λ * (f(V j) - f(V j + t R r))`!
      set Δ : ℝ := f (V j) - f (fun i => V j i + t * R r i)
      have hΔ : 0 < Δ := by linarith
      set lam : ℝ := max 1 (f (V j) / Δ + 1)
      have hlam1 : 1 ≤ lam := le_max_left _ _
      have hlam_pos : 0 < lam := by linarith
      have hconc_lam := hf_conc (V j) (fun i => V j i + (lam * t) * R r i) (1 / lam)
        (by positivity) (by rw [div_le_one hlam_pos]; exact hlam1)
      have heq_pt : (fun i => (1 - 1 / lam) * V j i + (1 / lam) * (V j i + (lam * t) * R r i)) =
          (fun i => V j i + t * R r i) := by
        ext i; field_simp [ne_of_gt hlam_pos]; ring
      rw [heq_pt] at hconc_lam
      have hbound : f (fun i => V j i + (lam * t) * R r i) ≤ 0 := by
        have h1 : lam * f (fun i => V j i + t * R r i) ≥
            lam * ((1 - 1 / lam) * f (V j) + (1 / lam) * f (fun i => V j i + (lam * t) * R r i)) :=
          mul_le_mul_of_nonneg_left hconc_lam (le_of_lt hlam_pos)
        have h2 : lam * ((1 - 1 / lam) * f (V j) +
            (1 / lam) * f (fun i => V j i + (lam * t) * R r i)) =
            (lam - 1) * f (V j) + f (fun i => V j i + (lam * t) * R r i) := by
          field_simp [ne_of_gt hlam_pos]
        rw [h2] at h1
        have h3 : f (V j) / Δ ≤ lam := by linarith [le_max_right (1 : ℝ) (f (V j) / Δ + 1)]
        have h4 : f (V j) ≤ lam * Δ := (div_le_iff₀ hΔ).mp h3
        dsimp [Δ] at h4
        linarith
      refine ⟨fun u => if u = j then 1 else 0, fun u => if u = r then lam * t else 0,
        fun u => by dsimp only; split_ifs <;> norm_num, by simp,
        fun u => by dsimp only; split_ifs; exact mul_nonneg (le_of_lt hlam_pos) (le_of_lt ht); exact le_refl 0, ?_⟩
      have heq : (fun i => (∑ u : Fin (m + 1), (if u = j then (1 : ℝ) else 0) * V u i) +
          ∑ u : Fin p, (if u = r then lam * t else 0) * R u i) =
          (fun i => V j i + (lam * t) * R r i) := by ext i; simp
      rw [heq]; exact hbound

end Theorem2_1

/-! ## Section 3: Theorem 2.2(iii) Escaping-Witness Descent Bridges -/

section Theorem2_2

/-- **Theorem 2.2(iii) countable-gate diagonalization lemma:**
If a gate's accepted input set `A(N)` violates every polylogarithmic bound `K * (N.log2 + 2)^e`,
while every short-lift budget `S(p, N)` and every enumerated smaller-dimensional gate `B(k, N)`
satisfies a polylogarithmic bound `C * (N.log2 + 2)^e`, then there exists an escaping sequence
`(N_n, x_n)` with `x_n ∈ A(N_n)`, `x_n ≥ n`, avoiding every short-lift budget `p ≤ n` and every
smaller gate `k ≤ n`. -/
theorem escaping_witness_diagonalization (e : ℕ)
    (A : ℕ → Finset ℕ)
    (S B : ℕ → ℕ → Finset ℕ)
    (hfail : ∀ K : ℕ, ∃ N : ℕ, K * (N.log2 + 2) ^ e < (A N).card)
    (hS : ∀ p : ℕ, ∃ C : ℕ, ∀ N : ℕ, (S p N).card ≤ C * (N.log2 + 2) ^ e)
    (hB : ∀ k : ℕ, ∃ C : ℕ, ∀ N : ℕ, (B k N).card ≤ C * (N.log2 + 2) ^ e) :
    ∀ n : ℕ, ∃ N x : ℕ, x ∈ A N ∧ n ≤ x ∧
      (∀ p ≤ n, x ∉ S p N) ∧ (∀ k ≤ n, x ∉ B k N) := by
  intro n
  choose CS hCS using hS
  choose CB hCB using hB
  set K : ℕ := (∑ p ∈ Finset.range (n + 1), CS p) + (∑ k ∈ Finset.range (n + 1), CB k) + n
  obtain ⟨N, hN⟩ := hfail K
  set bad : Finset ℕ :=
    (Finset.range (n + 1)).biUnion (fun p => S p N) ∪
    (Finset.range (n + 1)).biUnion (fun k => B k N) ∪
    Finset.range n
  have hbad_card : bad.card ≤ K * (N.log2 + 2) ^ e := by
    have hpow : 1 ≤ (N.log2 + 2) ^ e := Nat.one_le_pow _ _ (by omega)
    have h1 : ((Finset.range (n + 1)).biUnion (fun p => S p N)).card ≤
        (∑ p ∈ Finset.range (n + 1), CS p) * (N.log2 + 2) ^ e := by
      calc ((Finset.range (n + 1)).biUnion (fun p => S p N)).card
          ≤ ∑ p ∈ Finset.range (n + 1), (S p N).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ Finset.range (n + 1), CS p * (N.log2 + 2) ^ e :=
          Finset.sum_le_sum (fun p _ => hCS p N)
        _ = (∑ p ∈ Finset.range (n + 1), CS p) * (N.log2 + 2) ^ e := (Finset.sum_mul _ _ _).symm
    have h2 : ((Finset.range (n + 1)).biUnion (fun k => B k N)).card ≤
        (∑ k ∈ Finset.range (n + 1), CB k) * (N.log2 + 2) ^ e := by
      calc ((Finset.range (n + 1)).biUnion (fun k => B k N)).card
          ≤ ∑ k ∈ Finset.range (n + 1), (B k N).card := Finset.card_biUnion_le
        _ ≤ ∑ k ∈ Finset.range (n + 1), CB k * (N.log2 + 2) ^ e :=
          Finset.sum_le_sum (fun k _ => hCB k N)
        _ = (∑ k ∈ Finset.range (n + 1), CB k) * (N.log2 + 2) ^ e := (Finset.sum_mul _ _ _).symm
    have h3 : (Finset.range n).card ≤ n * (N.log2 + 2) ^ e := by
      rw [Finset.card_range]; exact Nat.le_mul_of_pos_right n (by omega)
    have hu1 : bad.card ≤
        ((Finset.range (n + 1)).biUnion (fun p => S p N)).card +
        ((Finset.range (n + 1)).biUnion (fun k => B k N)).card +
        (Finset.range n).card := by
      calc bad.card
          ≤ (((Finset.range (n + 1)).biUnion (fun p => S p N)) ∪
             ((Finset.range (n + 1)).biUnion (fun k => B k N))).card + (Finset.range n).card :=
            Finset.card_union_le _ _
        _ ≤ ((Finset.range (n + 1)).biUnion (fun p => S p N)).card +
            ((Finset.range (n + 1)).biUnion (fun k => B k N)).card + (Finset.range n).card := by
            linarith [Finset.card_union_le ((Finset.range (n + 1)).biUnion (fun p => S p N))
              ((Finset.range (n + 1)).biUnion (fun k => B k N))]
    calc bad.card
        ≤ (∑ p ∈ Finset.range (n + 1), CS p) * (N.log2 + 2) ^ e +
          (∑ k ∈ Finset.range (n + 1), CB k) * (N.log2 + 2) ^ e +
          n * (N.log2 + 2) ^ e := by linarith
      _ = K * (N.log2 + 2) ^ e := by dsimp [K]; ring
  have hdiff_pos : 0 < (A N \ bad).card := by
    have hs : (A N).card - bad.card ≤ (A N \ bad).card := Finset.le_card_sdiff bad (A N)
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff] at hx
  refine ⟨N, x, hx.1, ?_, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    exact hx.2 (Finset.mem_union_right _ (Finset.mem_range.mpr hlt))
  · intro p hp hxS
    exact hx.2 (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨p, Finset.mem_range.mpr (by omega), hxS⟩)))
  · intro k hk hxB
    exact hx.2 (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), hxB⟩)))

/-- **Theorem 2.2(iii) Galois-join rational projector algebra:**
Let `G` be a finite group acting by ring automorphisms on a commutative ring `R` (modeling the
Galois-conjugate commuting subalgebra of idempotent projectors on `V`), and let `q ∈ R` be an
idempotent (`q ^ 2 = q`). Then the Galois join `p := 1 - ∏_{σ ∈ G} (1 - σ • q)` satisfies:
1. `p` is `G`-invariant (`∀ τ ∈ G, τ • p = p`, hence defined over the fixed field `ℚ`);
2. `p` is idempotent (`p ^ 2 = p`);
3. `p` absorbs every conjugate (`∀ τ ∈ G, p * (τ • q) = τ • q`). -/
theorem galois_join_projector_invariance {G R : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing R]
    (act : G → R ≃+* R) (hcomp : ∀ τ σ x, act τ (act σ x) = act (τ * σ) x)
    (q : R) (hq : q * q = q) :
    let p : R := 1 - ∏ σ : G, (1 - act σ q)
    (∀ τ : G, act τ p = p) ∧
    (p * p = p) ∧
    (∀ τ : G, p * act τ q = act τ q) := by
  dsimp only
  have hprod_idem : (∏ σ : G, (1 - act σ q)) * (∏ σ : G, (1 - act σ q)) =
      ∏ σ : G, (1 - act σ q) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro σ _
    have hsq : act σ q * act σ q = act σ q := by rw [← map_mul, hq]
    calc (1 - act σ q) * (1 - act σ q) = 1 - 2 * act σ q + act σ q * act σ q := by ring
      _ = 1 - act σ q := by rw [hsq]; ring
  have hprod_kill : ∀ τ : G, (∏ σ : G, (1 - act σ q)) * act τ q = 0 := by
    intro τ
    rw [← Finset.mul_prod_erase Finset.univ (fun σ => 1 - act σ q) (Finset.mem_univ τ)]
    have hkill : (1 - act τ q) * act τ q = 0 := by
      have hsq : act τ q * act τ q = act τ q := by rw [← map_mul, hq]
      calc (1 - act τ q) * act τ q = act τ q - act τ q * act τ q := by ring
        _ = 0 := by rw [hsq]; ring
    calc (1 - act τ q) * (∏ x ∈ Finset.univ.erase τ, (1 - act x q)) * act τ q
        = ((1 - act τ q) * act τ q) * (∏ x ∈ Finset.univ.erase τ, (1 - act x q)) := by ring
      _ = 0 := by rw [hkill, zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro τ
    rw [map_sub, map_one, map_prod]
    congr 1
    have hsub : (∏ σ : G, act τ (1 - act σ q)) = ∏ σ : G, (1 - act (τ * σ) q) := by
      apply Finset.prod_congr rfl
      intro σ _
      rw [map_sub, map_one, hcomp]
    rw [hsub]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) (fun σ => 1 - act (τ * σ) q)
      (fun σ => 1 - act σ q) (fun _ => rfl)
  · calc (1 - ∏ σ : G, (1 - act σ q)) * (1 - ∏ σ : G, (1 - act σ q))
        = 1 - 2 * (∏ σ : G, (1 - act σ q)) +
          (∏ σ : G, (1 - act σ q)) * (∏ σ : G, (1 - act σ q)) := by ring
      _ = 1 - ∏ σ : G, (1 - act σ q) := by rw [hprod_idem]; ring
  · intro τ
    calc (1 - ∏ σ : G, (1 - act σ q)) * act τ q
        = act τ q - (∏ σ : G, (1 - act σ q)) * act τ q := by ring
      _ = act τ q := by rw [hprod_kill τ, sub_zero]

/-- **Theorem 2.2(iii) diagonalization contradiction from splicing:**
If an escaping sequence `(N_n, x_n)` avoids every enumerated smaller gate `B k` for `n ≥ k`,
then NO smaller gate `B k₀` can accept `x_n` for infinitely many `n`. -/
theorem escaping_splicing_contradiction
    (N x : ℕ → ℕ) (B : ℕ → ℕ → Finset ℕ)
    (havoid : ∀ n k, k ≤ n → x n ∉ B k (N n))
    (k₀ : ℕ) (hinf : ∀ M : ℕ, ∃ n ≥ M, x n ∈ B k₀ (N n)) : False := by
  obtain ⟨n, hn, hmem⟩ := hinf k₀
  exact havoid n k₀ hn hmem

end Theorem2_2

/-! ## Section 4: Theorem 2.4 Real-Empty Ellipsoid Schur-Complement Bridge -/

section Theorem2_4

/-- **Theorem 2.4 Schur-complement real-emptiness criterion:**
Let `A : Fin r → Fin r → ℝ` be a symmetric positive-definite matrix (`∀ v, ∑ i j, v i * A i j * v j ≥ 0`),
`b : Fin r → ℝ`, and `c : ℝ`. If `u : Fin r → ℝ` solves the normal equations `A u = b`
(`∀ i, ∑ j, A i j * u j = b i`) and the Schur complement `c - bᵀ u` is strictly positive, then
`Q(y) = yᵀ A y + 2 bᵀ y + c > 0` for **every** `y ∈ ℝ^r` (the ellipsoid has zero real points). -/
theorem schur_complement_real_empty_ellipsoid {r : ℕ}
    (A : Fin r → Fin r → ℝ) (b u : Fin r → ℝ) (c : ℝ)
    (hsym : ∀ i j, A i j = A j i)
    (hpsd : ∀ v : Fin r → ℝ, 0 ≤ ∑ i : Fin r, ∑ j : Fin r, v i * A i j * v j)
    (hAu : ∀ i : Fin r, (∑ j : Fin r, A i j * u j) = b i)
    (hschur : 0 < c - ∑ i : Fin r, b i * u i) :
    ∀ y : Fin r → ℝ,
      0 < (∑ i : Fin r, ∑ j : Fin r, y i * A i j * y j) + 2 * (∑ i : Fin r, b i * y i) + c := by
  intro y
  have hcomp :
      (∑ i : Fin r, ∑ j : Fin r, (y i + u i) * A i j * (y j + u j)) =
      (∑ i : Fin r, ∑ j : Fin r, y i * A i j * y j) +
      2 * (∑ i : Fin r, b i * y i) + (∑ i : Fin r, b i * u i) := by
    have hexp :
        (∑ i : Fin r, ∑ j : Fin r, (y i + u i) * A i j * (y j + u j)) =
        (∑ i : Fin r, ∑ j : Fin r, y i * A i j * y j) +
        (∑ i : Fin r, ∑ j : Fin r, y i * A i j * u j) +
        (∑ i : Fin r, ∑ j : Fin r, u i * A i j * y j) +
        (∑ i : Fin r, ∑ j : Fin r, u i * A i j * u j) := by
      simp only [add_mul, mul_add, Finset.sum_add_distrib]
      ring
    have h1 : (∑ i : Fin r, ∑ j : Fin r, y i * A i j * u j) = ∑ i : Fin r, b i * y i := by
      apply Finset.sum_congr rfl
      intro i _
      calc (∑ j : Fin r, y i * A i j * u j)
          = y i * (∑ j : Fin r, A i j * u j) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = b i * y i := by rw [hAu i]; ring
    have h2 : (∑ i : Fin r, ∑ j : Fin r, u i * A i j * y j) = ∑ i : Fin r, b i * y i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      calc (∑ i : Fin r, u i * A i j * y j)
          = y j * (∑ i : Fin r, A j i * u i) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [hsym i j]; ring
        _ = b j * y j := by rw [hAu j]; ring
    have h3 : (∑ i : Fin r, ∑ j : Fin r, u i * A i j * u j) = ∑ i : Fin r, b i * u i := by
      apply Finset.sum_congr rfl
      intro i _
      calc (∑ j : Fin r, u i * A i j * u j)
          = u i * (∑ j : Fin r, A i j * u j) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = b i * u i := by rw [hAu i]; ring
    rw [hexp, h1, h2, h3]
    ring
  have hnn := hpsd (fun i => y i + u i)
  linarith

end Theorem2_4

end CubicBeyondMinimization.Part1.Bridges
