import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Norm.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import CubicArithmeticBeyondMinimization.Part1_NonnegAndNoSquaring
import CubicArithmeticBeyondMinimization.Part1_JetsAndFields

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

/-! ## Section 1B: Complete General Cubic-Field Closure for Theorem 1.5 -/

section Theorem1_5_General

open Polynomial

private lemma det_fin3_add_smul (M : Matrix (Fin 3) (Fin 3) ℚ) (x : ℚ) :
    (x • (1 : Matrix (Fin 3) (Fin 3) ℚ) + M).det =
    x ^ 3 + M.trace * x ^ 2 + ((M.trace ^ 2 - (M ^ 2).trace) / 2) * x + M.det := by
  simp only [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, sq, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num
  ring

/-- Exact cubic norm expansion in any degree-3 field extension `K/ℚ`:
`N_{K/ℚ}(x + v) = x^3 + Tr(v) x^2 + q(v) x + N(v)` with `q(v) = (Tr(v)^2 - Tr(v^2)) / 2`. -/
theorem cubic_field_norm_expansion {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (hdim : Module.finrank ℚ K = 3) (x : ℚ) (v : K) :
    Algebra.norm ℚ (algebraMap ℚ K x + v) =
    x ^ 3 + Algebra.trace ℚ K v * x ^ 2 +
      ((Algebra.trace ℚ K v ^ 2 - Algebra.trace ℚ K (v ^ 2)) / 2) * x +
      Algebra.norm ℚ v := by
  let b : Module.Basis (Fin 3) ℚ K := (Module.finBasis ℚ K).reindex (finCongr hdim)
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b,
    Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b]
  have hM : Algebra.leftMulMatrix b (algebraMap ℚ K x + v) =
      x • (1 : Matrix (Fin 3) (Fin 3) ℚ) + Algebra.leftMulMatrix b v := by
    rw [map_add, Algebra.algebraMap_eq_smul_one, map_smul, map_one]
  have hM2 : Algebra.leftMulMatrix b (v ^ 2) = Algebra.leftMulMatrix b v ^ 2 := by
    rw [map_pow]
  rw [hM, hM2]
  exact det_fin3_add_smul (Algebra.leftMulMatrix b v) x

private lemma cubic_field_q_eq_norm_mul_trace_inv {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (hdim : Module.finrank ℚ K = 3) {v : K} (hv : v ≠ 0) :
    (Algebra.trace ℚ K v ^ 2 - Algebra.trace ℚ K (v ^ 2)) / 2 =
    Algebra.norm ℚ v * Algebra.trace ℚ K v⁻¹ := by
  have h1 := cubic_field_norm_expansion hdim 1 v
  have hm1 := cubic_field_norm_expansion hdim (-1) v
  have hv1 : algebraMap ℚ K 1 + v = v * (algebraMap ℚ K 1 + v⁻¹) := by
    rw [mul_add, mul_inv_cancel₀ hv, map_one, mul_one, add_comm]
  have hvm1 : algebraMap ℚ K (-1) + v = v * (algebraMap ℚ K 1 + (-v⁻¹)) := by
    rw [mul_add, mul_neg, mul_inv_cancel₀ hv, map_neg, map_one, mul_one]; ring
  have hN1 : Algebra.norm ℚ (algebraMap ℚ K 1 + v) =
      Algebra.norm ℚ v * (1 + Algebra.trace ℚ K v⁻¹ +
        (Algebra.trace ℚ K v⁻¹ ^ 2 - Algebra.trace ℚ K (v⁻¹ ^ 2)) / 2 + Algebra.norm ℚ v⁻¹) := by
    rw [hv1, map_mul, cubic_field_norm_expansion hdim 1 v⁻¹]; ring
  have hNm1 : Algebra.norm ℚ (algebraMap ℚ K (-1) + v) =
      Algebra.norm ℚ v * (1 - Algebra.trace ℚ K v⁻¹ +
        (Algebra.trace ℚ K v⁻¹ ^ 2 - Algebra.trace ℚ K (v⁻¹ ^ 2)) / 2 - Algebra.norm ℚ v⁻¹) := by
    rw [hvm1, map_mul, cubic_field_norm_expansion hdim 1 (-v⁻¹)]
    have htr_neg : Algebra.trace ℚ K (-v⁻¹) = -Algebra.trace ℚ K v⁻¹ := map_neg _ _
    have hsq_neg : (-v⁻¹) ^ 2 = v⁻¹ ^ 2 := by ring
    have hN_neg : Algebra.norm ℚ (-v⁻¹) = -Algebra.norm ℚ v⁻¹ := by
      have : -v⁻¹ = algebraMap ℚ K (-1) * v⁻¹ := by simp
      rw [this, map_mul, Algebra.norm_algebraMap, hdim]; ring
    rw [htr_neg, hsq_neg, hN_neg]; ring
  have hNv_inv : Algebra.norm ℚ v * Algebra.norm ℚ v⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hv, map_one]
  linarith

/-- **Theorem 1.5(ii) General Cubic-Field Existence:**
Over **every** cubic number field `K/ℚ`, there exist `a, b ∈ K` and `c ∈ ℚ` with `c ≠ 0` such that
`N(x + a y + b z) - N(-x + a y + b z) - 2 N(x) = c x y z` identically for all `x, y, z ∈ ℚ`. -/
theorem cubic_field_exists_three_block_identity
    {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (hdim : Module.finrank ℚ K = 3) :
    ∃ (a b : K) (c : ℚ), c ≠ 0 ∧ ∀ x y z : ℚ,
      Algebra.norm ℚ (algebraMap ℚ K x + y • a + z • b) -
      Algebra.norm ℚ (algebraMap ℚ K (-x) + y • a + z • b) -
      2 * Algebra.norm ℚ (algebraMap ℚ K x) = c * x * y * z := by
  let tr : K →ₗ[ℚ] ℚ := Algebra.trace ℚ K
  have htr1 : tr 1 = 3 := by
    change Algebra.trace ℚ K 1 = 3
    rw [show (1 : K) = algebraMap ℚ K 1 from (map_one _).symm, Algebra.trace_algebraMap, hdim]
    norm_num
  have hrange : LinearMap.range tr = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / 3) • (1 : K), ?_⟩
    rw [map_smul, htr1, smul_eq_mul]; ring
  have hker_dim : Module.finrank ℚ (LinearMap.ker tr) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker tr
    rw [hrange, finrank_top, Module.finrank_self, hdim] at h
    omega
  let e : Module.Basis (Fin 2) ℚ (LinearMap.ker tr) :=
    (Module.finBasis ℚ (LinearMap.ker tr)).reindex (finCongr hker_dim)
  set s : K := (e 0).1
  set t : K := (e 1).1
  have hst_indep : ∀ c₁ c₂ : ℚ, c₁ • s + c₂ • t = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h0
    have hsub : c₁ • e 0 + c₂ • e 1 = 0 := Subtype.ext h0
    have hlin := Fintype.linearIndependent_iff.mp e.linearIndependent ![c₁, c₂]
    have hsum : ∑ i : Fin 2, (![c₁, c₂] i) • e i = 0 := by
      rw [Fin.sum_univ_two]; exact hsub
    exact ⟨hlin hsum 0, hlin hsum 1⟩
  have hs0 : s ≠ 0 := by
    intro h0; have := (hst_indep 1 0 (by simp [h0])).1; norm_num at this
  have ht0 : t ≠ 0 := by
    intro h0; have := (hst_indep 0 1 (by simp [h0])).2; norm_num at this
  set a : K := s⁻¹
  set b : K := t⁻¹
  have hab_indep : ∀ c₁ c₂ : ℚ, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h0
    have hmul : s * t * (c₁ • a + c₂ • b) = 0 := by rw [h0, mul_zero]
    have hsimp : c₁ • t + c₂ • s = 0 := by
      have : s * t * (c₁ • a + c₂ • b) = c₁ • t + c₂ • s := by
        rw [mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
        have h1 : s * t * a = t := by dsimp [a]; field_simp [hs0]
        have h2 : s * t * b = s := by dsimp [b]; field_simp [ht0]
        rw [h1, h2]
      rwa [← this]
    have h := hst_indep c₂ c₁ (by rw [add_comm]; exact hsimp)
    exact ⟨h.2, h.1⟩
  have hqa : (tr a ^ 2 - tr (a ^ 2)) / 2 = 0 := by
    rw [cubic_field_q_eq_norm_mul_trace_inv hdim (inv_ne_zero hs0), inv_inv]
    have hts : tr s = 0 := (e 0).2
    change Algebra.norm ℚ a * tr s = 0
    rw [hts, mul_zero]
  have hqb : (tr b ^ 2 - tr (b ^ 2)) / 2 = 0 := by
    rw [cubic_field_q_eq_norm_mul_trace_inv hdim (inv_ne_zero ht0), inv_inv]
    have htt : tr t = 0 := (e 1).2
    change Algebra.norm ℚ b * tr t = 0
    rw [htt, mul_zero]
  let Bform : K → K → ℚ := fun u v => tr u * tr v - tr (u * v)
  have hB_add_right : ∀ u v₁ v₂, Bform u (v₁ + v₂) = Bform u v₁ + Bform u v₂ := by
    intro u v₁ v₂; dsimp [Bform]; rw [mul_add, map_add, map_add]; ring
  have hB_smul_right : ∀ u (r : ℚ) v, Bform u (r • v) = r * Bform u v := by
    intro u r v; dsimp [Bform]; rw [Algebra.mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hB_symm : ∀ u v, Bform u v = Bform v u := by
    intro u v; dsimp [Bform]; rw [mul_comm u v]; ring
  have hBab_ne : Bform a b ≠ 0 := by
    intro hBab0
    have hBaa0 : Bform a a = 0 := by
      dsimp [Bform]; rw [← sq, ← sq]; linarith [hqa]
    have hBbb0 : Bform b b = 0 := by
      dsimp [Bform]; rw [← sq, ← sq]; linarith [hqb]
    let L : K →ₗ[ℚ] (Fin 2 → ℚ) :=
      { toFun := fun w => ![Bform a w, Bform b w]
        map_add' := fun w₁ w₂ => by ext i; fin_cases i <;> simp [hB_add_right]
        map_smul' := fun r w => by ext i; fin_cases i <;> simp [hB_smul_right] }
    have ha_ker : a ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]; ext i; fin_cases i
      · exact hBaa0
      · change Bform b a = 0; rw [hB_symm]; exact hBab0
    have hb_ker : b ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]; ext i; fin_cases i
      · exact hBab0
      · exact hBbb0
    have hker_ge2 : 2 ≤ Module.finrank ℚ (LinearMap.ker L) := by
      let W : Submodule ℚ (LinearMap.ker L) :=
        Submodule.span ℚ {⟨a, ha_ker⟩, ⟨b, hb_ker⟩}
      have hli : LinearIndependent ℚ (![(⟨a, ha_ker⟩ : LinearMap.ker L), ⟨b, hb_ker⟩]) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have h0 : g 0 • a + g 1 • b = 0 := by
          have := congr_arg Subtype.val hg
          simpa [Fin.sum_univ_two] using this
        have ⟨h0', h1'⟩ := hab_indep (g 0) (g 1) h0
        intro i; fin_cases i <;> assumption
      have hle := hli.fintype_card_le_finrank
      simpa using hle
    have hrange_lt2 : Module.finrank ℚ (LinearMap.range L) < 2 := by
      have h := LinearMap.finrank_range_add_finrank_ker L
      rw [hdim] at h; omega
    -- A subspace of `Fin 2 → ℚ` of dimension `< 2` has a nonzero orthogonal vector `(λ, μ)`
    have hex_orth : ∃ lam mu : ℚ, (lam ≠ 0 ∨ mu ≠ 0) ∧ ∀ w : K, lam * Bform a w + mu * Bform b w = 0 := by
      by_cases h0 : ∀ w : K, Bform a w = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, fun w => by simp [h0 w]⟩
      · push Not at h0
        obtain ⟨w₀, hw₀⟩ := h0
        refine ⟨-Bform b w₀, Bform a w₀, Or.inr hw₀, fun w => ?_⟩
        -- Since `range L` has dim `< 2` and `L w₀ ≠ 0`, `L w` is a scalar multiple of `L w₀`
        have hdim1 : Module.finrank ℚ (LinearMap.range L) = 1 := by
          have hpos : 0 < Module.finrank ℚ (LinearMap.range L) := by
            apply Module.finrank_pos_iff_exists_ne_zero.mpr
            refine ⟨⟨L w₀, ⟨w₀, rfl⟩⟩, ?_⟩
            intro hzero
            have hval : L w₀ = 0 := congr_arg Subtype.val hzero
            exact hw₀ (congr_fun hval 0)
          omega
        have hdep : ¬ LinearIndependent ℚ ![⟨L w₀, ⟨w₀, rfl⟩⟩, (⟨L w, ⟨w, rfl⟩⟩ : LinearMap.range L)] := by
          intro hli
          have hle := hli.fintype_card_le_finrank
          simp only [Fintype.card_fin, hdim1] at hle
          omega
        rw [Fintype.not_linearIndependent_iff] at hdep
        obtain ⟨g, hsum, i, hgi⟩ := hdep
        have h0' : g 0 * Bform a w₀ + g 1 * Bform a w = 0 := by
          have := congr_fun (congr_arg Subtype.val hsum) 0
          simpa [Fin.sum_univ_two, L] using this
        have h1' : g 0 * Bform b w₀ + g 1 * Bform b w = 0 := by
          have := congr_fun (congr_arg Subtype.val hsum) 1
          simpa [Fin.sum_univ_two, L] using this
        have hg1 : g 1 ≠ 0 := by
          intro hg10
          rw [hg10, zero_mul, add_zero] at h0'
          have hg0 : g 0 = 0 := (mul_eq_zero.mp h0').resolve_right hw₀
          fin_cases i
          · exact hgi hg0
          · exact hgi hg10
        have hcomb : g 1 * (-Bform b w₀ * Bform a w + Bform a w₀ * Bform b w) = 0 := by
          linear_combination -Bform b w₀ * h0' + Bform a w₀ * h1'
        exact (mul_eq_zero.mp hcomb).resolve_left hg1
    obtain ⟨lam, mu, hne, horth⟩ := hex_orth
    set u : K := lam • a + mu • b
    have hu0 : u ≠ 0 := by
      intro h0
      have ⟨hl, hm⟩ := hab_indep lam mu h0
      rcases hne with h | h <;> contradiction
    have hBu : ∀ w : K, Bform u w = 0 := by
      intro w
      calc Bform u w = Bform w u := hB_symm u w
        _ = lam * Bform w a + mu * Bform w b := by
            dsimp [u]; rw [hB_add_right, hB_smul_right, hB_smul_right]
        _ = lam * Bform a w + mu * Bform b w := by rw [hB_symm w a, hB_symm w b]
        _ = 0 := horth w
    have htru : tr u = 0 := by
      have h1 := hBu 1
      dsimp [Bform] at h1
      rw [htr1, mul_one] at h1
      linarith
    have hinv := hBu u⁻¹
    dsimp [Bform] at hinv
    rw [htru, zero_mul, zero_sub, mul_inv_cancel₀ hu0, htr1] at hinv
    norm_num at hinv
  refine ⟨a, b, 2 * Bform a b, by exact mul_ne_zero two_ne_zero hBab_ne, ?_⟩
  intro x y z
  have h1 := cubic_field_norm_expansion hdim x (y • a + z • b)
  have h2 := cubic_field_norm_expansion hdim (-x) (y • a + z • b)
  have h3 : Algebra.norm ℚ (algebraMap ℚ K x) = x ^ 3 := by
    rw [Algebra.norm_algebraMap, hdim]
  have hqv : (tr (y • a + z • b) ^ 2 - tr ((y • a + z • b) ^ 2)) / 2 = Bform a b * y * z := by
    have htr_lin : tr (y • a + z • b) = y * tr a + z * tr b := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hsq_exp : (y • a + z • b) ^ 2 = (y ^ 2) • (a ^ 2) + (2 * y * z) • (a * b) + (z ^ 2) • (b ^ 2) := by
      have hba : b * a = a * b := mul_comm b a
      simp only [sq, add_mul, mul_add, smul_mul_smul_comm, hba]
      have hmid : (y * z) • (a * b) + (z * y) • (a * b) = (2 * y * z) • (a * b) := by
        rw [← add_smul]; congr 1; ring
      rw [← hmid]; abel
    have htr_sq : tr ((y • a + z • b) ^ 2) =
        y ^ 2 * tr (a ^ 2) + (2 * y * z) * tr (a * b) + z ^ 2 * tr (b ^ 2) := by
      rw [hsq_exp, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [htr_lin, htr_sq]
    dsimp [Bform]
    linear_combination y ^ 2 * hqa + z ^ 2 * hqb
  rw [add_assoc (algebraMap ℚ K x), add_assoc (algebraMap ℚ K (-x)), h1, h2, h3]
  change (x ^ 3 + tr (y • a + z • b) * x ^ 2 +
      ((tr (y • a + z • b) ^ 2 - tr ((y • a + z • b) ^ 2)) / 2) * x + Algebra.norm ℚ (y • a + z • b)) -
    ((-x) ^ 3 + tr (y • a + z • b) * (-x) ^ 2 +
      ((tr (y • a + z • b) ^ 2 - tr ((y • a + z • b) ^ 2)) / 2) * (-x) + Algebra.norm ℚ (y • a + z • b)) -
    2 * x ^ 3 = 2 * Bform a b * x * y * z
  rw [hqv]
  ring

private lemma cayley_hamilton_fin3 (M : Matrix (Fin 3) (Fin 3) ℚ) :
    M ^ 3 - M.trace • M ^ 2 + ((M.trace ^ 2 - (M ^ 2).trace) / 2) • M - M.det • 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, Matrix.det_fin_three, Matrix.trace_fin_three,
      pow_succ, pow_zero, Matrix.mul_apply, Matrix.one_mul, Fin.sum_univ_three, smul_eq_mul] <;>
    (norm_num; ring)

private lemma cubic_field_elem_cubic_poly {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (hdim : Module.finrank ℚ K = 3) (u : K) :
    u ^ 3 - (Algebra.trace ℚ K u) • u ^ 2 +
      ((Algebra.trace ℚ K u ^ 2 - Algebra.trace ℚ K (u ^ 2)) / 2) • u -
      algebraMap ℚ K (Algebra.norm ℚ u) = 0 := by
  let b : Module.Basis (Fin 3) ℚ K := (Module.finBasis ℚ K).reindex (finCongr hdim)
  set w : K := u ^ 3 - (Algebra.trace ℚ K u) • u ^ 2 +
      ((Algebra.trace ℚ K u ^ 2 - Algebra.trace ℚ K (u ^ 2)) / 2) • u -
      algebraMap ℚ K (Algebra.norm ℚ u)
  have hMw : Algebra.leftMulMatrix b w = 0 := by
    dsimp only [w]
    rw [map_sub, map_add, map_sub, map_pow, map_smul, map_pow, map_smul,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b,
      Algebra.norm_eq_matrix_det b, map_pow]
    exact cayley_hamilton_fin3 (Algebra.leftMulMatrix b u)
  -- `leftMulMatrix b w = 0` forces `w = 0` by injectivity of `leftMulMatrix`!
  exact Algebra.leftMulMatrix_injective b (by rw [hMw, map_zero])

private lemma cubic_poly_natDegree_three (a b c : ℚ) :
    (X ^ 3 - C a * X ^ 2 + C b * X - C c : ℚ[X]).natDegree = 3 := by
  have hlt : (-C a * X ^ 2 + C b * X - C c : ℚ[X]).natDegree < (X ^ 3 : ℚ[X]).natDegree := by
    rw [natDegree_X_pow]
    have d1 : (-C a * X ^ 2 : ℚ[X]).natDegree ≤ 2 :=
      le_trans natDegree_mul_le (by rw [natDegree_neg, natDegree_C, natDegree_X_pow])
    have d2 : (C b * X : ℚ[X]).natDegree ≤ 1 :=
      le_trans natDegree_mul_le (by rw [natDegree_C, natDegree_X])
    have d3 : (C c : ℚ[X]).natDegree ≤ 0 := by rw [natDegree_C]
    have d12 := le_trans (natDegree_add_le _ _) (max_le d1 (le_trans d2 (by norm_num)))
    have d123 := le_trans (natDegree_sub_le _ _) (max_le d12 (le_trans d3 (by norm_num)))
    omega
  have heq : (X ^ 3 - C a * X ^ 2 + C b * X - C c : ℚ[X]) =
      X ^ 3 + (-C a * X ^ 2 + C b * X - C c) := by ring
  rw [heq, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma cubic_poly_monic (a b c : ℚ) :
    (X ^ 3 - C a * X ^ 2 + C b * X - C c : ℚ[X]).Monic := by
  have hlt : (-C a * X ^ 2 + C b * X - C c : ℚ[X]).natDegree < (X ^ 3 : ℚ[X]).natDegree := by
    rw [natDegree_X_pow]
    have d1 : (-C a * X ^ 2 : ℚ[X]).natDegree ≤ 2 :=
      le_trans natDegree_mul_le (by rw [natDegree_neg, natDegree_C, natDegree_X_pow])
    have d2 : (C b * X : ℚ[X]).natDegree ≤ 1 :=
      le_trans natDegree_mul_le (by rw [natDegree_C, natDegree_X])
    have d3 : (C c : ℚ[X]).natDegree ≤ 0 := by rw [natDegree_C]
    have d12 := le_trans (natDegree_add_le _ _) (max_le d1 (le_trans d2 (by norm_num)))
    have d123 := le_trans (natDegree_sub_le _ _) (max_le d12 (le_trans d3 (by norm_num)))
    omega
  have heq : (X ^ 3 - C a * X ^ 2 + C b * X - C c : ℚ[X]) =
      X ^ 3 + (-C a * X ^ 2 + C b * X - C c) := by ring
  rw [heq]
  exact (monic_X_pow 3).add_of_left (Polynomial.degree_lt_degree hlt)

private lemma cubic_field_nonrat_minpoly {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (hdim : Module.finrank ℚ K = 3) (u : K)
    (hnonrat : ∀ r : ℚ, u ≠ algebraMap ℚ K r) :
    minpoly ℚ u =
      X ^ 3 - C (Algebra.trace ℚ K u) * X ^ 2 +
      C ((Algebra.trace ℚ K u ^ 2 - Algebra.trace ℚ K (u ^ 2)) / 2) * X -
      C (Algebra.norm ℚ u) := by
  let p : ℚ[X] := X ^ 3 - C (Algebra.trace ℚ K u) * X ^ 2 +
    C ((Algebra.trace ℚ K u ^ 2 - Algebra.trace ℚ K (u ^ 2)) / 2) * X - C (Algebra.norm ℚ u)
  have hp_monic : p.Monic := cubic_poly_monic _ _ _
  have hp_deg : p.natDegree = 3 := cubic_poly_natDegree_three _ _ _
  have hp_eval : aeval u p = 0 := by
    simp only [p, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
    have h0 := cubic_field_elem_cubic_poly hdim u
    simpa [Algebra.smul_def] using h0
  have hdvd : minpoly ℚ u ∣ p := minpoly.dvd ℚ u hp_eval
  have hdeg_dvd : (minpoly ℚ u).natDegree ∣ 3 := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral u : IsIntegral ℚ u)
    have h2 := Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({u} : Set K)) K
    rw [hdim, h1] at h2
    exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({u} : Set K)) K, h2.symm⟩
  have hdeg_ne1 : (minpoly ℚ u).natDegree ≠ 1 := by
    intro h1
    have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral u : IsIntegral ℚ u)
    have hlin : minpoly ℚ u = X + C ((minpoly ℚ u).coeff 0) := by
      ext n
      rw [coeff_add, coeff_X, coeff_C]
      rcases n with _ | (_ | n)
      · simp
      · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
            ite_eq_right_iff.mpr (fun h => by omega), add_zero]
        have := hmon.coeff_natDegree; rwa [h1] at this
      · rw [ite_eq_right_iff.mpr (fun h => by omega),
            ite_eq_right_iff.mpr (fun h => by omega), add_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h0 := minpoly.aeval ℚ u
    rw [hlin, map_add, aeval_X, aeval_C] at h0
    exact hnonrat (-((minpoly ℚ u).coeff 0)) (by
      rw [map_neg]; exact eq_neg_of_add_eq_zero_left h0)
  have hdeg_pos : 0 < (minpoly ℚ u).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral u)
  have hdeg3 : (minpoly ℚ u).natDegree = 3 := by
    have hle : (minpoly ℚ u).natDegree ≤ 3 :=
      le_trans (Polynomial.natDegree_le_of_dvd hdvd hp_monic.ne_zero) (le_of_eq hp_deg)
    rcases hdeg_dvd with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by nlinarith
    have hk_le : k ≤ 3 := by nlinarith
    interval_cases k <;> omega
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Algebra.IsIntegral.isIntegral u)) hp_monic hdvd (by rw [hp_deg, hdeg3])).symm

private lemma fixed_by_nontriv_aut_eq_rat {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (hdim : Module.finrank ℚ K = 3)
    (σ : K ≃ₐ[ℚ] K) {u : K} (hu : σ u ≠ u) :
    ∀ x : K, σ x = x → ∃ r : ℚ, x = algebraMap ℚ K r := by
  let Fix : IntermediateField ℚ K :=
    { carrier := {x : K | σ x = x}
      add_mem' := fun {a b} ha hb => by change σ (a + b) = a + b; rw [map_add, ha, hb]
      mul_mem' := fun {a b} ha hb => by change σ (a * b) = a * b; rw [map_mul, ha, hb]
      zero_mem' := map_zero σ
      one_mem' := map_one σ
      inv_mem' := fun {a} ha => by change σ a⁻¹ = a⁻¹; rw [map_inv₀, ha]
      algebraMap_mem' := fun r => AlgEquiv.commutes σ r }
  have hFix_ne_top : Fix.toSubmodule ≠ ⊤ := by
    intro htop
    have : u ∈ Fix.toSubmodule := htop ▸ Submodule.mem_top
    exact hu this
  have hFix_dim : Module.finrank ℚ Fix = 1 := by
    have hdvd : Module.finrank ℚ Fix ∣ 3 := by
      have h := Module.finrank_mul_finrank ℚ Fix K
      rw [hdim] at h; exact ⟨Module.finrank Fix K, h.symm⟩
    have hpos : 0 < Module.finrank ℚ Fix := Module.finrank_pos
    have hlt : Module.finrank ℚ Fix < 3 := by
      by_contra hge
      have hle : Module.finrank ℚ Fix.toSubmodule ≤ Module.finrank ℚ K := Submodule.finrank_le _
      change Module.finrank ℚ Fix ≤ Module.finrank ℚ K at hle
      have heq3 : Module.finrank ℚ Fix.toSubmodule = Module.finrank ℚ K := by
        change Module.finrank ℚ Fix = Module.finrank ℚ K; omega
      exact hFix_ne_top (Submodule.eq_top_of_finrank_eq heq3)
    rcases hdvd with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by nlinarith
    have hk_le : k ≤ 3 := by nlinarith
    interval_cases k <;> omega
  intro x hx
  have hsub : (⊥ : IntermediateField ℚ K).toSubmodule = Fix.toSubmodule := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro y hy
      rcases IntermediateField.mem_bot.mp hy with ⟨r, rfl⟩
      exact AlgEquiv.commutes σ r
    · change Module.finrank ℚ (⊥ : IntermediateField ℚ K) = Module.finrank ℚ Fix
      rw [IntermediateField.finrank_bot, hFix_dim]
  have hx_bot : x ∈ (⊥ : IntermediateField ℚ K) := by
    change x ∈ (⊥ : IntermediateField ℚ K).toSubmodule
    rw [hsub]; exact hx
  rcases IntermediateField.mem_bot.mp hx_bot with ⟨r, rfl⟩
  exact ⟨r, rfl⟩

/-- **Theorem 1.5(i) General Cyclic Cubic-Field Two-Block Identity:**
Over **every** cyclic cubic field `K/ℚ` (carrying a nontrivial `σ : K ≃ₐ[ℚ] K`), there exist
`u, w ∈ K` and `c ∈ ℚ` with `c ≠ 0` such that
`N_K(x + u y + w z) - N_K(x + σ(u) y + w z) = c x y z` identically for all `x, y, z ∈ ℚ`. -/
theorem cubic_field_cyclic_two_block_general
    {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (hdim : Module.finrank ℚ K = 3) (σ : K ≃ₐ[ℚ] K) (hσ : σ ≠ AlgEquiv.refl) :
    ∃ (u w : K) (c : ℚ), c ≠ 0 ∧ ∀ x y z : ℚ,
      Algebra.norm ℚ (algebraMap ℚ K x + y • u + z • w) -
      Algebra.norm ℚ (algebraMap ℚ K x + y • σ u + z • w) = c * x * y * z := by
  have hex : ∃ u : K, σ u ≠ u := by
    by_contra hall; push Not at hall
    apply hσ; ext x; exact hall x
  obtain ⟨u, hu⟩ := hex
  have hnonrat : ∀ r : ℚ, u ≠ algebraMap ℚ K r := by
    intro r hr; apply hu; rw [hr, AlgEquiv.commutes]
  have hFix_rat := fixed_by_nontriv_aut_eq_rat hdim σ hu
  have hσ2_ne : σ (σ u) ≠ u := by
    intro h2
    obtain ⟨s₁, hs₁⟩ := hFix_rat (u + σ u) (by rw [map_add, h2, add_comm])
    obtain ⟨s₂, hs₂⟩ := hFix_rat (u * σ u) (by rw [map_mul, h2, mul_comm])
    have hq_eval : aeval u (X ^ 2 - C s₁ * X + C s₂) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      rw [← hs₁, ← hs₂]; ring
    have hdvd := minpoly.dvd ℚ u hq_eval
    have hmin_deg : (minpoly ℚ u).natDegree = 3 := by
      rw [cubic_field_nonrat_minpoly hdim u hnonrat]; exact cubic_poly_natDegree_three _ _ _
    have hq_ne : (X ^ 2 - C s₁ * X + C s₂ : ℚ[X]) ≠ 0 := by
      intro h0
      have := congr_arg (fun f => f.coeff 2) h0
      simp [coeff_X_pow, coeff_C_mul_X, coeff_C] at this
    have hq_deg : (X ^ 2 - C s₁ * X + C s₂ : ℚ[X]).natDegree ≤ 2 := by
      have d1 : (X ^ 2 : ℚ[X]).natDegree ≤ 2 := by rw [natDegree_X_pow]
      have d2 : (C s₁ * X : ℚ[X]).natDegree ≤ 1 :=
        le_trans natDegree_mul_le (by rw [natDegree_C, natDegree_X])
      have d3 : (C s₂ : ℚ[X]).natDegree ≤ 0 := by rw [natDegree_C]
      exact le_trans (natDegree_add_le _ _) (max_le (le_trans (natDegree_sub_le _ _) (max_le d1 (by omega))) (by omega))
    have hle := Polynomial.natDegree_le_of_dvd hdvd hq_ne
    omega
  have hσ2_ne_σ : σ (σ u) ≠ σ u := fun h => hu (σ.injective h)
  have hσ3_u : σ (σ (σ u)) = u := by
    let pK : K[X] := (minpoly ℚ u).map (algebraMap ℚ K)
    have hpK_deg : pK.natDegree = 3 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective,
        cubic_field_nonrat_minpoly hdim u hnonrat]
      exact cubic_poly_natDegree_three _ _ _
    have hpK_ne : pK ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hpK_deg; omega
    have hroot : ∀ k : ℕ, pK.eval ((σ ^ k) u) = 0 := by
      intro k
      have h1 : Polynomial.aeval ((σ ^ k) u) (minpoly ℚ u) = 0 := by
        have := congr_arg ((σ ^ k : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K) (minpoly.aeval ℚ u)
        rw [map_zero, ← Polynomial.aeval_algHom_apply] at this
        exact this
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h1
      exact h1
    have hmem : ∀ k : ℕ, (σ ^ k) u ∈ pK.roots := fun k =>
      (Polynomial.mem_roots hpK_ne).mpr (hroot k)
    have hcard_le : pK.roots.card ≤ 3 := le_trans (Polynomial.card_roots' pK) (le_of_eq hpK_deg)
    classical
    by_contra h3
    have h3_1 : σ (σ (σ u)) ≠ σ u := fun h => hσ2_ne (σ.injective h)
    have h3_2 : σ (σ (σ u)) ≠ σ (σ u) := fun h => hσ2_ne_σ (σ.injective h)
    let S : Finset K := {u, σ u, σ (σ u), σ (σ (σ u))}
    have hS_card : S.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hu.symm, hσ2_ne.symm, Ne.symm h3]),
        Finset.card_insert_of_notMem (by simp [hσ2_ne_σ.symm, Ne.symm h3_1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm h3_2]),
        Finset.card_singleton]
    have hS_sub : S.val ⊆ pK.roots := by
      intro x hx
      have hx' : x ∈ S := hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl | rfl
      · exact hmem 0
      · exact hmem 1
      · exact hmem 2
      · exact hmem 3
    have hle4 : 4 ≤ pK.roots.card := by
      calc 4 = S.val.card := hS_card.symm
        _ ≤ pK.roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hS_sub)
    omega
  have hσ3_all : ∀ α : K, σ (σ (σ α)) = α := by
    let F3 : IntermediateField ℚ K :=
      { carrier := {x : K | σ (σ (σ x)) = x}
        add_mem' := fun {a b} ha hb => by change σ (σ (σ (a + b))) = a + b; rw [map_add, map_add, map_add, ha, hb]
        mul_mem' := fun {a b} ha hb => by change σ (σ (σ (a * b))) = a * b; rw [map_mul, map_mul, map_mul, ha, hb]
        zero_mem' := by simp
        one_mem' := by simp
        inv_mem' := fun {a} ha => by change σ (σ (σ a⁻¹)) = a⁻¹; rw [map_inv₀, map_inv₀, map_inv₀, ha]
        algebraMap_mem' := fun r => by simp }
    have hu_in : u ∈ F3 := hσ3_u
    have hF3_top : F3.toSubmodule = ⊤ := by
      have hdvd : Module.finrank ℚ F3 ∣ 3 := by
        have h := Module.finrank_mul_finrank ℚ F3 K
        rw [hdim] at h; exact ⟨Module.finrank F3 K, h.symm⟩
      have hgt1 : 1 < Module.finrank ℚ F3 := by
        by_contra hle1
        have hdim1 : Module.finrank ℚ F3 = 1 := by
          have := Module.finrank_pos (R := ℚ) (M := F3); omega
        have hbot : (⊥ : IntermediateField ℚ K).toSubmodule = F3.toSubmodule :=
          Submodule.eq_of_le_of_finrank_eq
            (fun y hy => by
              rcases IntermediateField.mem_bot.mp hy with ⟨r, rfl⟩; simp [F3])
            (by change Module.finrank ℚ (⊥ : IntermediateField ℚ K) = Module.finrank ℚ F3
                rw [IntermediateField.finrank_bot, hdim1])
        have : u ∈ (⊥ : IntermediateField ℚ K) := by
          change u ∈ (⊥ : IntermediateField ℚ K).toSubmodule; rw [hbot]; exact hu_in
        rcases IntermediateField.mem_bot.mp this with ⟨r, hr⟩
        exact hnonrat r hr.symm
      have hdim3 : Module.finrank ℚ F3.toSubmodule = Module.finrank ℚ K := by
        have hle : Module.finrank ℚ F3.toSubmodule ≤ Module.finrank ℚ K := Submodule.finrank_le _
        change Module.finrank ℚ F3 ≤ Module.finrank ℚ K at hle
        change Module.finrank ℚ F3 = Module.finrank ℚ K
        rcases hdvd with ⟨k, hk⟩
        have hk_pos : 1 ≤ k := by nlinarith
        have hk_le : k ≤ 3 := by nlinarith
        interval_cases k <;> omega
      exact Submodule.eq_top_of_finrank_eq hdim3
    intro α
    have : α ∈ F3.toSubmodule := hF3_top ▸ Submodule.mem_top
    exact this
  have hnorm_prod : ∀ α : K, algebraMap ℚ K (Algebra.norm ℚ α) = α * σ α * σ (σ α) := by
    intro α
    by_cases hrat : ∃ r : ℚ, α = algebraMap ℚ K r
    · rcases hrat with ⟨r, rfl⟩
      rw [Algebra.norm_algebraMap, hdim, map_pow, AlgEquiv.commutes, AlgEquiv.commutes]; ring
    · push Not at hrat
      have hσα_ne : σ α ≠ α := fun hfix => by
        obtain ⟨r, hr⟩ := hFix_rat α hfix; exact hrat r hr
      have hσ2α_ne : σ (σ α) ≠ α := fun h => by
        have h1 := congr_arg σ h
        rw [hσ3_all α] at h1
        exact hσα_ne h1.symm
      have hσ2α_ne_σα : σ (σ α) ≠ σ α := fun h => hσα_ne (σ.injective h)
      let pK : K[X] := (minpoly ℚ α).map (algebraMap ℚ K)
      let qK : K[X] := (X - C α) * (X - C (σ α)) * (X - C (σ (σ α)))
      have hpK_mon : pK.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral α)).map _
      have hqK_mon : qK.Monic := ((monic_X_sub_C α).mul (monic_X_sub_C (σ α))).mul (monic_X_sub_C (σ (σ α)))
      have hroot : ∀ k : ℕ, pK.eval ((σ ^ k) α) = 0 := by
        intro k
        have h1 : Polynomial.aeval ((σ ^ k) α) (minpoly ℚ α) = 0 := by
          have := congr_arg ((σ ^ k : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K) (minpoly.aeval ℚ α)
          rw [map_zero, ← Polynomial.aeval_algHom_apply] at this
          exact this
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h1
        exact h1
      have hd1 : (X - C α) ∣ pK := Polynomial.dvd_iff_isRoot.mpr (hroot 0)
      have hd2 : (X - C (σ α)) ∣ pK := Polynomial.dvd_iff_isRoot.mpr (hroot 1)
      have hd3 : (X - C (σ (σ α))) ∣ pK := Polynomial.dvd_iff_isRoot.mpr (hroot 2)
      have hcop12 : IsCoprime (X - C α) (X - C (σ α)) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hσα_ne.symm).isUnit
      have hcop13 : IsCoprime (X - C α) (X - C (σ (σ α))) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hσ2α_ne.symm).isUnit
      have hcop23 : IsCoprime (X - C (σ α)) (X - C (σ (σ α))) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hσ2α_ne_σα.symm).isUnit
      have hqdvd : qK ∣ pK := (hcop13.mul_left hcop23).mul_dvd (hcop12.mul_dvd hd1 hd2) hd3
      have hpK_deg : pK.natDegree = 3 := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective,
          cubic_field_nonrat_minpoly hdim α hrat]
        exact cubic_poly_natDegree_three _ _ _
      have hqK_deg : qK.natDegree = 3 := by
        dsimp [qK]
        rw [natDegree_mul ((monic_X_sub_C α).mul (monic_X_sub_C (σ α))).ne_zero (monic_X_sub_C _).ne_zero,
          natDegree_mul (monic_X_sub_C α).ne_zero (monic_X_sub_C (σ α)).ne_zero,
          natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
      have hpeq : qK = pK :=
        (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hqK_mon hpK_mon hqdvd (by rw [hpK_deg, hqK_deg])).symm
      have h0 := congr_arg (fun f => f.eval 0) hpeq
      simp only [qK, pK, cubic_field_nonrat_minpoly hdim α hrat, Polynomial.map_sub,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at h0
      simp only [zero_sub, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, sub_zero, add_zero, zero_add] at h0
      linear_combination h0
  set w : K := u * σ u
  set V : K := (u - σ u) * (σ u - σ (σ u)) * (σ (σ u) - u)
  have hV_ne : V ≠ 0 := by
    dsimp [V]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hu.symm)
      (sub_ne_zero.mpr hσ2_ne_σ.symm)) (sub_ne_zero.mpr hσ2_ne)
  have hV_fix : σ V = V := by
    dsimp [V]; simp only [map_mul, map_sub, hσ3_u]; ring
  obtain ⟨c, hc⟩ := hFix_rat V hV_fix
  have hc_ne : c ≠ 0 := fun h0 => hV_ne (by rw [hc, h0, map_zero])
  refine ⟨u, w, c, hc_ne, fun x y z => ?_⟩
  apply (algebraMap ℚ K).injective
  rw [map_sub, hnorm_prod, hnorm_prod]
  simp only [map_add, map_mul, map_smul, AlgEquiv.commutes, hσ3_u, w, Algebra.smul_def]
  rw [← hc]
  dsimp [V]
  ring

private lemma aeval_surj_of_finrank_three {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] (hdimL : Module.finrank ℚ L = 3) (α : L)
    (hdegα : (minpoly ℚ α).natDegree = 3) :
    ∀ x : L, ∃ p : ℚ[X], Polynomial.aeval α p = x := by
  let S : Submodule ℚ L := (Polynomial.aeval (R := ℚ) α).toLinearMap.range
  have hli : LinearIndependent ℚ (![1, α, α ^ 2] : Fin 3 → L) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let p : ℚ[X] := C (g 0) + C (g 1) * X + C (g 2) * X ^ 2
    have hp0 : Polynomial.aeval α p = 0 := by
      simp only [p, map_add, map_mul, map_pow, aeval_C, aeval_X]
      rw [Fin.sum_univ_three] at hg
      simpa [Algebra.smul_def] using hg
    have hp_zero : p = 0 := by
      by_contra hpne
      have hdvd : minpoly ℚ α ∣ p := minpoly.dvd ℚ α hp0
      have hle : (minpoly ℚ α).natDegree ≤ p.natDegree := Polynomial.natDegree_le_of_dvd hdvd hpne
      have hp_le : p.natDegree ≤ 2 := by
        have d0 : (C (g 0) : ℚ[X]).natDegree ≤ 0 := by rw [natDegree_C]
        have d1 : (C (g 1) * X : ℚ[X]).natDegree ≤ 1 :=
          le_trans natDegree_mul_le (by rw [natDegree_C, natDegree_X])
        have d2 : (C (g 2) * X ^ 2 : ℚ[X]).natDegree ≤ 2 :=
          le_trans natDegree_mul_le (by rw [natDegree_C, natDegree_X_pow])
        exact le_trans (natDegree_add_le _ _)
          (max_le (le_trans (natDegree_add_le _ _) (max_le (by omega) (by omega))) d2)
      omega
    intro i
    have hci := congr_arg (fun q : ℚ[X] => q.coeff i.1) hp_zero
    fin_cases i
    · simpa [p, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] using hci
    · simpa [p, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] using hci
    · simpa [p, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] using hci
  have hmem_S : ∀ i : Fin 3, (![1, α, α ^ 2] : Fin 3 → L) i ∈ S := by
    intro i; fin_cases i
    · exact ⟨1, by simp⟩
    · exact ⟨X, by simp⟩
    · exact ⟨X ^ 2, by simp⟩
  have hliS : LinearIndependent ℚ (fun i : Fin 3 => (⟨![1, α, α ^ 2] i, hmem_S i⟩ : S)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    exact Fintype.linearIndependent_iff.mp hli g (by
      have := congr_arg Subtype.val hg
      simpa [Fin.sum_univ_three] using this)
  have hge3 : 3 ≤ Module.finrank ℚ S := by
    have := hliS.fintype_card_le_finrank
    simpa using this
  have hle3 : Module.finrank ℚ S ≤ 3 := by
    rw [← hdimL]; exact Submodule.finrank_le S
  have hStop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  intro x
  have hx : x ∈ S := hStop ▸ Submodule.mem_top
  exact hx

/-- **Theorem 1.5(iii) Complete General Non-Galois Two-Block Obstruction:**
Over any two cubic number fields `K, H / ℚ` with `K` non-Galois (`∀ σ : K ≃ₐ[ℚ] K, σ = refl`),
if two scaled norm blocks `c N_K(x u₁ + y u₂ + z u₃)` and `d N_H(x v₁ + y v₂ + z v₃)` agree on
all three coordinate planes `x = 0`, `y = 0`, `z = 0`, then they agree identically on all of `ℚ³`. -/
theorem cubic_field_nonGalois_two_block_impossible
    {K H : Type*} [Field K] [Field H] [Algebra ℚ K] [Algebra ℚ H]
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ H]
    (hdimK : Module.finrank ℚ K = 3) (hdimH : Module.finrank ℚ H = 3)
    (hNonGalois : ∀ σ : K ≃ₐ[ℚ] K, σ = AlgEquiv.refl)
    (c d : ℚ) (u₁ u₂ u₃ : K) (v₁ v₂ v₃ : H)
    (hx0 : ∀ y z : ℚ, c * Algebra.norm ℚ (y • u₂ + z • u₃) = d * Algebra.norm ℚ (y • v₂ + z • v₃))
    (hy0 : ∀ x z : ℚ, c * Algebra.norm ℚ (x • u₁ + z • u₃) = d * Algebra.norm ℚ (x • v₁ + z • v₃))
    (hz0 : ∀ x y : ℚ, c * Algebra.norm ℚ (x • u₁ + y • u₂) = d * Algebra.norm ℚ (x • v₁ + y • v₂)) :
    ∀ x y z : ℚ,
      c * Algebra.norm ℚ (x • u₁ + y • u₂ + z • u₃) =
      d * Algebra.norm ℚ (x • v₁ + y • v₂ + z • v₃) := by
  by_cases hc : c = 0
  · subst hc
    have hd_or : d = 0 ∨ (v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0) := by
      by_cases hd : d = 0
      · exact Or.inl hd
      · right
        have hv1 : v₁ = 0 := by
          have h := hy0 1 0; simp only [zero_mul, one_smul, zero_smul, add_zero] at h
          exact (Algebra.norm_eq_zero_iff (R := ℚ)).mp ((mul_eq_zero.mp h.symm).resolve_left hd)
        have hv2 : v₂ = 0 := by
          have h := hx0 1 0; simp only [zero_mul, one_smul, zero_smul, add_zero] at h
          exact (Algebra.norm_eq_zero_iff (R := ℚ)).mp ((mul_eq_zero.mp h.symm).resolve_left hd)
        have hv3 : v₃ = 0 := by
          have h := hx0 0 1; simp only [zero_mul, one_smul, zero_smul, zero_add] at h
          exact (Algebra.norm_eq_zero_iff (R := ℚ)).mp ((mul_eq_zero.mp h.symm).resolve_left hd)
        exact ⟨hv1, hv2, hv3⟩
    intro x y z
    rcases hd_or with rfl | ⟨rfl, rfl, rfl⟩
    · simp only [zero_mul]
    · simp only [zero_mul, Algebra.smul_def, mul_zero, add_zero, Algebra.norm_zero]
  by_cases hd : d = 0
  · subst hd
    have hu1 : u₁ = 0 := by
      have h := hy0 1 0; simp only [zero_mul, one_smul, zero_smul, add_zero] at h
      exact (Algebra.norm_eq_zero_iff (R := ℚ)).mp ((mul_eq_zero.mp h).resolve_left hc)
    have hu2 : u₂ = 0 := by
      have h := hx0 1 0; simp only [zero_mul, one_smul, zero_smul, add_zero] at h
      exact (Algebra.norm_eq_zero_iff (R := ℚ)).mp ((mul_eq_zero.mp h).resolve_left hc)
    have hu3 : u₃ = 0 := by
      have h := hx0 0 1; simp only [zero_mul, one_smul, zero_smul, zero_add] at h
      exact (Algebra.norm_eq_zero_iff (R := ℚ)).mp ((mul_eq_zero.mp h).resolve_left hc)
    intro x y z; rw [hu1, hu2, hu3]; simp only [zero_mul, Algebra.smul_def, mul_zero, add_zero, Algebra.norm_zero]
  by_cases hu1 : u₁ = 0
  · have hv1 : v₁ = 0 := by
      have h := hy0 1 0; simp only [hu1, one_smul, zero_smul, add_zero, Algebra.norm_zero, mul_zero] at h
      exact (Algebra.norm_eq_zero_iff (R := ℚ)).mp ((mul_eq_zero.mp h.symm).resolve_left hd)
    intro x y z; rw [hu1, hv1]
    rw [show x • (0 : K) + y • u₂ + z • u₃ = y • u₂ + z • u₃ by simp [Algebra.smul_def],
        show x • (0 : H) + y • v₂ + z • v₃ = y • v₂ + z • v₃ by simp [Algebra.smul_def]]
    exact hx0 y z
  by_cases hu2 : u₂ = 0
  · have hv2 : v₂ = 0 := by
      have h := hx0 1 0; simp only [hu2, one_smul, zero_smul, add_zero, Algebra.norm_zero, mul_zero] at h
      exact (Algebra.norm_eq_zero_iff (R := ℚ)).mp ((mul_eq_zero.mp h.symm).resolve_left hd)
    intro x y z; rw [hu2, hv2]
    rw [show x • u₁ + y • (0 : K) + z • u₃ = x • u₁ + z • u₃ by simp [Algebra.smul_def],
        show x • v₁ + y • (0 : H) + z • v₃ = x • v₁ + z • v₃ by simp [Algebra.smul_def]]
    exact hy0 x z
  by_cases hu3 : u₃ = 0
  · have hv3 : v₃ = 0 := by
      have h := hx0 0 1; simp only [hu3, one_smul, zero_smul, zero_add, Algebra.norm_zero, mul_zero] at h
      exact (Algebra.norm_eq_zero_iff (R := ℚ)).mp ((mul_eq_zero.mp h.symm).resolve_left hd)
    intro x y z; rw [hu3, hv3]
    rw [show x • u₁ + y • u₂ + z • (0 : K) = x • u₁ + y • u₂ by simp [Algebra.smul_def],
        show x • v₁ + y • v₂ + z • (0 : H) = x • v₁ + y • v₂ by simp [Algebra.smul_def]]
    exact hz0 x y
  -- All `u_i ≠ 0`, hence `v_1 ≠ 0`
  have hv1 : v₁ ≠ 0 := by
    intro h0
    have h := hy0 1 0; simp only [h0, one_smul, zero_smul, add_zero, Algebra.norm_zero, mul_zero] at h
    exact hu1 ((Algebra.norm_eq_zero_iff (R := ℚ)).mp ((mul_eq_zero.mp h).resolve_left hc))
  have hscale : c * Algebra.norm ℚ u₁ = d * Algebra.norm ℚ v₁ := by
    have h := hy0 1 0; simpa only [one_smul, zero_smul, add_zero] using h
  have hscale_ne : c * Algebra.norm ℚ u₁ ≠ 0 :=
    mul_ne_zero hc (fun h0 => hu1 ((Algebra.norm_eq_zero_iff (R := ℚ)).mp h0))
  set u : K := u₂ * u₁⁻¹
  set v : K := u₃ * u₁⁻¹
  set u' : H := v₂ * v₁⁻¹
  set v' : H := v₃ * v₁⁻¹
  have hfactorK : ∀ x y z : ℚ,
      x • u₁ + y • u₂ + z • u₃ = u₁ * (algebraMap ℚ K x + y • u + z • v) := by
    intro x y z
    rw [mul_add, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
    have h1 : u₁ * algebraMap ℚ K x = x • u₁ := by rw [Algebra.smul_def, mul_comm]
    have h2 : u₁ * u = u₂ := by dsimp [u]; field_simp [hu1]
    have h3 : u₁ * v = u₃ := by dsimp [v]; field_simp [hu1]
    rw [h1, h2, h3]
  have hfactorH : ∀ x y z : ℚ,
      x • v₁ + y • v₂ + z • v₃ = v₁ * (algebraMap ℚ H x + y • u' + z • v') := by
    intro x y z
    rw [mul_add, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
    have h1 : v₁ * algebraMap ℚ H x = x • v₁ := by rw [Algebra.smul_def, mul_comm]
    have h2 : v₁ * u' = v₂ := by dsimp [u']; field_simp [hv1]
    have h3 : v₁ * v' = v₃ := by dsimp [v']; field_simp [hv1]
    rw [h1, h2, h3]
  have hmatch_pair : ∀ (a : K) (a' : H),
      (∀ x : ℚ, Algebra.norm ℚ (algebraMap ℚ K x + a) = Algebra.norm ℚ (algebraMap ℚ H x + a')) →
      (∃ r : ℚ, a = algebraMap ℚ K r ∧ a' = algebraMap ℚ H r) ∨
      (∃ φ : K ≃ₐ[ℚ] H, φ a = a') := by
    intro a a' hNx
    have h0 := hNx 0; have h1 := hNx 1; have hm1 := hNx (-1); have h2 := hNx 2
    rw [cubic_field_norm_expansion hdimK, cubic_field_norm_expansion hdimH] at h0 h1 hm1 h2
    have hN : Algebra.norm ℚ a = Algebra.norm ℚ a' := by linarith
    have htr : Algebra.trace ℚ K a = Algebra.trace ℚ H a' := by linarith
    have hq : (Algebra.trace ℚ K a ^ 2 - Algebra.trace ℚ K (a ^ 2)) / 2 =
        (Algebra.trace ℚ H a' ^ 2 - Algebra.trace ℚ H (a' ^ 2)) / 2 := by linarith
    by_cases hrat : ∃ r : ℚ, a = algebraMap ℚ K r
    · left
      rcases hrat with ⟨r, rfl⟩
      refine ⟨r, rfl, ?_⟩
      have htr_r : Algebra.trace ℚ K (algebraMap ℚ K r) = 3 * r := by
        rw [Algebra.trace_algebraMap, hdimK]; ring
      have htr2_r : Algebra.trace ℚ K (algebraMap ℚ K r ^ 2) = 3 * r ^ 2 := by
        rw [← map_pow, Algebra.trace_algebraMap, hdimK]; ring
      have hN_r : Algebra.norm ℚ (algebraMap ℚ K r) = r ^ 3 := by
        rw [Algebra.norm_algebraMap, hdimK]
      have hcube : (a' - algebraMap ℚ H r) ^ 3 = 0 := by
        have hch := cubic_field_elem_cubic_poly hdimH a'
        rw [← hq, ← htr, ← hN, htr_r, htr2_r, hN_r] at hch
        have hcoef : ((3 * r) ^ 2 - 3 * r ^ 2) / 2 = 3 * r ^ 2 := by ring
        rw [hcoef] at hch
        have hsub : (a' - algebraMap ℚ H r) ^ 3 =
            a' ^ 3 - (3 * r) • a' ^ 2 + (3 * r ^ 2) • a' - algebraMap ℚ H (r ^ 3) := by
          simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]
          ring
        rw [hsub]; exact hch
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hcube)
    · right
      push Not at hrat
      have hrat' : ∀ r : ℚ, a' ≠ algebraMap ℚ H r := by
        intro r hr
        have htr_r : Algebra.trace ℚ H (algebraMap ℚ H r) = 3 * r := by
          rw [Algebra.trace_algebraMap, hdimH]; ring
        have htr2_r : Algebra.trace ℚ H (algebraMap ℚ H r ^ 2) = 3 * r ^ 2 := by
          rw [← map_pow, Algebra.trace_algebraMap, hdimH]; ring
        have hN_r : Algebra.norm ℚ (algebraMap ℚ H r) = r ^ 3 := by
          rw [Algebra.norm_algebraMap, hdimH]
        have hcube : (a - algebraMap ℚ K r) ^ 3 = 0 := by
          have hch := cubic_field_elem_cubic_poly hdimK a
          rw [hq, htr, hN, hr, htr_r, htr2_r, hN_r] at hch
          have hcoef : ((3 * r) ^ 2 - 3 * r ^ 2) / 2 = 3 * r ^ 2 := by ring
          rw [hcoef] at hch
          have hsub : (a - algebraMap ℚ K r) ^ 3 =
              a ^ 3 - (3 * r) • a ^ 2 + (3 * r ^ 2) • a - algebraMap ℚ K (r ^ 3) := by
            simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]
            ring
          rw [hsub]; exact hch
        exact hrat r (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hcube))
      have hmin_eq : minpoly ℚ a = minpoly ℚ a' := by
        rw [cubic_field_nonrat_minpoly hdimK a hrat, cubic_field_nonrat_minpoly hdimH a' hrat',
          hq, htr, hN]
      have hdeg_a : (minpoly ℚ a).natDegree = 3 := by
        rw [cubic_field_nonrat_minpoly hdimK a hrat]
        exact cubic_poly_natDegree_three _ _ _
      have hdeg_a' : (minpoly ℚ a').natDegree = 3 := by rw [← hmin_eq, hdeg_a]
      have ha_surj : ∀ x : K, ∃ p : ℚ[X], Polynomial.aeval a p = x :=
        aeval_surj_of_finrank_three hdimK a hdeg_a
      have ha'_surj : ∀ y : H, ∃ p : ℚ[X], Polynomial.aeval a' p = y :=
        aeval_surj_of_finrank_three hdimH a' hdeg_a'
      have hker : ∀ p : ℚ[X], Polynomial.aeval a p = 0 ↔ Polynomial.aeval a' p = 0 := by
        intro p
        rw [← minpoly.dvd_iff (A := ℚ) (x := a), ← minpoly.dvd_iff (A := ℚ) (x := a'), hmin_eq]
      have hwd : ∀ p q : ℚ[X], Polynomial.aeval a p = Polynomial.aeval a q →
          Polynomial.aeval a' p = Polynomial.aeval a' q := by
        intro p q hpq
        have h0 : Polynomial.aeval a (p - q) = 0 := by rw [map_sub, hpq, sub_self]
        exact sub_eq_zero.mp (by rw [← map_sub]; exact (hker (p - q)).mp h0)
      have hwd' : ∀ p q : ℚ[X], Polynomial.aeval a' p = Polynomial.aeval a' q →
          Polynomial.aeval a p = Polynomial.aeval a q := by
        intro p q hpq
        have h0 : Polynomial.aeval a' (p - q) = 0 := by rw [map_sub, hpq, sub_self]
        exact sub_eq_zero.mp (by rw [← map_sub]; exact (hker (p - q)).mpr h0)
      let f : K → H := fun x => Polynomial.aeval a' (ha_surj x).choose
      let g : H → K := fun y => Polynomial.aeval a (ha'_surj y).choose
      have hf_eval : ∀ p : ℚ[X], f (Polynomial.aeval a p) = Polynomial.aeval a' p := fun p =>
        hwd _ p (ha_surj (Polynomial.aeval a p)).choose_spec
      have hg_eval : ∀ p : ℚ[X], g (Polynomial.aeval a' p) = Polynomial.aeval a p := fun p =>
        hwd' _ p (ha'_surj (Polynomial.aeval a' p)).choose_spec
      let φ : K ≃ₐ[ℚ] H :=
        { toFun := f
          invFun := g
          left_inv := fun x => by
            obtain ⟨p, rfl⟩ := ha_surj x; rw [hf_eval, hg_eval]
          right_inv := fun y => by
            obtain ⟨p, rfl⟩ := ha'_surj y; rw [hg_eval, hf_eval]
          map_mul' := fun x₁ x₂ => by
            obtain ⟨p₁, rfl⟩ := ha_surj x₁
            obtain ⟨p₂, rfl⟩ := ha_surj x₂
            rw [← map_mul, hf_eval, hf_eval, hf_eval, map_mul]
          map_add' := fun x₁ x₂ => by
            obtain ⟨p₁, rfl⟩ := ha_surj x₁
            obtain ⟨p₂, rfl⟩ := ha_surj x₂
            rw [← map_add, hf_eval, hf_eval, hf_eval, map_add]
          commutes' := fun r => by
            have := hf_eval (C r); simpa using this }
      refine ⟨φ, ?_⟩
      have := hf_eval X; simpa [φ] using this
  have hNu : ∀ x : ℚ, Algebra.norm ℚ (algebraMap ℚ K x + u) = Algebra.norm ℚ (algebraMap ℚ H x + u') := by
    intro x
    have hz := hz0 x 1
    have hK := hfactorK x 1 0
    have hH := hfactorH x 1 0
    simp only [one_smul, zero_smul, add_zero] at hz hK hH
    rw [hK, hH, map_mul, map_mul, ← mul_assoc, ← mul_assoc, hscale] at hz
    have hd_ne : d * Algebra.norm ℚ v₁ ≠ 0 := by rw [← hscale]; exact hscale_ne
    exact mul_left_cancel₀ hd_ne hz
  have hNv : ∀ x : ℚ, Algebra.norm ℚ (algebraMap ℚ K x + v) = Algebra.norm ℚ (algebraMap ℚ H x + v') := by
    intro x
    have hy := hy0 x 1
    have hK := hfactorK x 0 1
    have hH := hfactorH x 0 1
    simp only [one_smul, zero_smul, add_zero] at hy hK hH
    rw [hK, hH, map_mul, map_mul, ← mul_assoc, ← mul_assoc, hscale] at hy
    have hd_ne : d * Algebra.norm ℚ v₁ ≠ 0 := by rw [← hscale]; exact hscale_ne
    exact mul_left_cancel₀ hd_ne hy
  have hnorm_eq : ∀ x y z : ℚ,
      Algebra.norm ℚ (algebraMap ℚ K x + y • u + z • v) =
      Algebra.norm ℚ (algebraMap ℚ H x + y • u' + z • v') := by
    rcases hmatch_pair u u' hNu with ⟨ru, hu_eq, hu'_eq⟩ | ⟨φ, hφ⟩
    · rcases hmatch_pair v v' hNv with ⟨rv, hv_eq, hv'_eq⟩ | ⟨ψ, hψ⟩
      · intro x y z
        rw [hu_eq, hu'_eq, hv_eq, hv'_eq]
        have hK' : algebraMap ℚ K x + y • algebraMap ℚ K ru + z • algebraMap ℚ K rv =
            algebraMap ℚ K (x + y * ru + z * rv) := by
          simp [Algebra.smul_def, map_add, map_mul]
        have hH' : algebraMap ℚ H x + y • algebraMap ℚ H ru + z • algebraMap ℚ H rv =
            algebraMap ℚ H (x + y * ru + z * rv) := by
          simp [Algebra.smul_def, map_add, map_mul]
        rw [hK', hH', Algebra.norm_algebraMap, Algebra.norm_algebraMap, hdimK, hdimH]
      · intro x y z
        rw [hu_eq, hu'_eq]
        have hmap : ψ (algebraMap ℚ K x + y • algebraMap ℚ K ru + z • v) =
            algebraMap ℚ H x + y • algebraMap ℚ H ru + z • v' := by
          simp [map_add, map_smul, AlgEquiv.commutes, hψ]
        rw [← hmap]
        exact (Algebra.norm_eq_of_algEquiv ψ _).symm
    · rcases hmatch_pair v v' hNv with ⟨rv, hv_eq, hv'_eq⟩ | ⟨ψ, hψ⟩
      · intro x y z
        rw [hv_eq, hv'_eq]
        have hmap : φ (algebraMap ℚ K x + y • u + z • algebraMap ℚ K rv) =
            algebraMap ℚ H x + y • u' + z • algebraMap ℚ H rv := by
          simp [map_add, map_smul, AlgEquiv.commutes, hφ]
        rw [← hmap]
        exact (Algebra.norm_eq_of_algEquiv φ _).symm
      · exact CubicBeyondMinimization.Part1.JetsAndFields.triple_product_nonGalois_obstruction
          (fun φ₁ φ₂ => CubicBeyondMinimization.Part1.JetsAndFields.nonGalois_algEquiv_unique hNonGalois φ₁ φ₂)
          u v u' v' ⟨φ, hφ⟩ ⟨ψ, hψ⟩
  intro x y z
  rw [hfactorK, hfactorH, map_mul, map_mul, ← mul_assoc, ← mul_assoc, hscale, hnorm_eq x y z]

end Theorem1_5_General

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

/-! ## Section 4B: Theorem 2.4(iii) Complete Asymptotic Real-Empty Ellipsoid Ceiling `2D ≤ r + 3` -/

section Theorem2_4_Ceiling

open Polynomial Filter Topology

private lemma tendsto_finset_sum_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ → ℝ) (L : ι → ℝ) (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun u => ∑ i ∈ s, f i u) atTop (𝓝 (∑ i ∈ s, L i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

/-- **Theorem 2.4(iii) Complete Asymptotic Power-Graph Degree Ceiling:**
Let `P(u, z) = ∑_k c_k(u) z^k ∈ ℝ[u][z]` be any nonzero bivariate polynomial of total degree
`deg_u(c_k) + k ≤ r + 3` (such as `det M(u, z)` by `ellipsoid_det_totalDegree_le`).
If for all sufficiently large integers `u`, `P_u(u^D - 1) > 0`, `P_u(u^D) ≤ 0`, and
`P_u(u^D + 1) > 0` (the real-emptiness sign pattern isolating `z = u^D`), then
`2 * D ≤ r + 3` (equivalently `D ≤ ⌊(r + 3) / 2⌋`). -/
theorem real_empty_ellipsoid_power_graph_ceiling (r D : ℕ) (P : Polynomial (Polynomial ℝ))
    (hdeg : ∀ k : ℕ, P.coeff k ≠ 0 → (P.coeff k).natDegree + k ≤ r + 3)
    (U₀ : ℕ)
    (hsign : ∀ u : ℕ, U₀ ≤ u →
      let Pu : Polynomial ℝ := P.map (Polynomial.evalRingHom (u : ℝ))
      0 < Pu.eval ((u : ℝ) ^ D - 1) ∧ Pu.eval ((u : ℝ) ^ D) ≤ 0 ∧ 0 < Pu.eval ((u : ℝ) ^ D + 1)) :
    2 * D ≤ r + 3 := by
  by_cases hD0 : D = 0
  · omega
  have hDpos : 1 ≤ D := Nat.pos_of_ne_zero hD0
  -- First, `P` must have at least one nonzero coefficient (else `P_u = 0`, contradicting `0 < Pu.eval ...`)
  have hPne : P ≠ 0 := by
    intro h0
    have h := (hsign U₀ le_rfl).1
    rw [h0, Polynomial.map_zero, Polynomial.eval_zero] at h
    exact lt_irrefl 0 h
  have hS_ne : P.support.Nonempty := Polynomial.support_nonempty.mpr hPne
  -- Define weighted exponent `e(k) = deg(c_k) + k * D` on `P.support`, and let `E` be its maximum
  let e : ℕ → ℕ := fun k => (P.coeff k).natDegree + k * D
  obtain ⟨kmax, hkmax_mem, hkmax_le⟩ := Finset.exists_max_image P.support e hS_ne
  set E : ℕ := e kmax
  -- Define the top-weight subset `S_top = {k ∈ P.support | e k = E}`
  let S_top : Finset ℕ := P.support.filter (fun k => e k = E)
  have hStop_ne : S_top.Nonempty := ⟨kmax, Finset.mem_filter.mpr ⟨hkmax_mem, rfl⟩⟩
  -- For every `u ≥ max U₀ 2`, IVT + MVT give `ξ₀ ∈ [u^D - 1, u^D]` with `P_u(ξ₀) = 0`
  -- and `ξ₁ ∈ (u^D - 1, u^D + 1)` with `P_u'(ξ₁) = 0`.
  have hroots : ∀ u : ℕ, max U₀ 2 ≤ u →
      let Pu : Polynomial ℝ := P.map (Polynomial.evalRingHom (u : ℝ))
      (∃ ξ₀ ∈ Set.Icc ((u : ℝ) ^ D - 1) ((u : ℝ) ^ D), Pu.eval ξ₀ = 0) ∧
      (∃ ξ₁ ∈ Set.Icc ((u : ℝ) ^ D - 1) ((u : ℝ) ^ D + 1), Pu.derivative.eval ξ₁ = 0) := by
    intro u hu
    have huU : U₀ ≤ u := le_trans (le_max_left _ _) hu
    obtain ⟨hL, hM, hR⟩ := hsign u huU
    set Pu : Polynomial ℝ := P.map (Polynomial.evalRingHom (u : ℝ))
    have hcont : Continuous (fun z : ℝ => Pu.eval z) := Pu.continuous
    have hcont' : Continuous (fun z : ℝ => Pu.derivative.eval z) := Pu.derivative.continuous
    constructor
    · have h0_in : (0 : ℝ) ∈ Set.Icc (Pu.eval ((u : ℝ) ^ D)) (Pu.eval ((u : ℝ) ^ D - 1)) :=
        ⟨hM, le_of_lt hL⟩
      have hivt := intermediate_value_Icc' (by linarith : (u : ℝ) ^ D - 1 ≤ (u : ℝ) ^ D)
        hcont.continuousOn h0_in
      obtain ⟨ξ₀, hξ₀_mem, hξ₀_eq⟩ := hivt
      exact ⟨ξ₀, hξ₀_mem, hξ₀_eq⟩
    · have hdiff1 : ∀ z ∈ Set.Ioo ((u : ℝ) ^ D - 1) ((u : ℝ) ^ D),
          HasDerivAt (fun t => Pu.eval t) (Pu.derivative.eval z) z :=
        fun z _ => Pu.hasDerivAt z
      have hdiff2 : ∀ z ∈ Set.Ioo ((u : ℝ) ^ D) ((u : ℝ) ^ D + 1),
          HasDerivAt (fun t => Pu.eval t) (Pu.derivative.eval z) z :=
        fun z _ => Pu.hasDerivAt z
      obtain ⟨η₁, hη₁_mem, hη₁_eq⟩ := exists_hasDerivAt_eq_slope (fun t => Pu.eval t)
        (fun t => Pu.derivative.eval t) (by linarith : (u : ℝ) ^ D - 1 < (u : ℝ) ^ D)
        hcont.continuousOn hdiff1
      obtain ⟨η₂, hη₂_mem, hη₂_eq⟩ := exists_hasDerivAt_eq_slope (fun t => Pu.eval t)
        (fun t => Pu.derivative.eval t) (by linarith : (u : ℝ) ^ D < (u : ℝ) ^ D + 1)
        hcont.continuousOn hdiff2
      have hη₁_neg : Pu.derivative.eval η₁ < 0 := by
        rw [hη₁_eq, show (u : ℝ) ^ D - ((u : ℝ) ^ D - 1) = 1 by ring, div_one]; linarith
      have hη₂_pos : 0 < Pu.derivative.eval η₂ := by
        rw [hη₂_eq, show (u : ℝ) ^ D + 1 - (u : ℝ) ^ D = 1 by ring, div_one]; linarith
      have hη_lt : η₁ ≤ η₂ := le_of_lt (lt_trans hη₁_mem.2 hη₂_mem.1)
      have h0_in : (0 : ℝ) ∈ Set.Icc (Pu.derivative.eval η₁) (Pu.derivative.eval η₂) :=
        ⟨le_of_lt hη₁_neg, le_of_lt hη₂_pos⟩
      obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := intermediate_value_Icc hη_lt hcont'.continuousOn h0_in
      refine ⟨ξ₁, ⟨le_trans (le_of_lt hη₁_mem.1) hξ₁_mem.1, le_trans hξ₁_mem.2 (le_of_lt hη₂_mem.2)⟩, hξ₁_eq⟩
  -- Pick sequences `ξ₀ u` and `ξ₁ u` for `u : ℕ`
  have hseq0 : ∃ ξ₀ : ℕ → ℝ, ∀ u : ℕ, max U₀ 2 ≤ u →
      ξ₀ u ∈ Set.Icc ((u : ℝ) ^ D - 1) ((u : ℝ) ^ D) ∧
      (P.map (Polynomial.evalRingHom (u : ℝ))).eval (ξ₀ u) = 0 := by
    refine ⟨fun u => if h : max U₀ 2 ≤ u then (hroots u h).1.choose else 0, fun u hu => ?_⟩
    simp only [hu, ↓reduceDIte]
    exact (hroots u hu).1.choose_spec
  have hseq1 : ∃ ξ₁ : ℕ → ℝ, ∀ u : ℕ, max U₀ 2 ≤ u →
      ξ₁ u ∈ Set.Icc ((u : ℝ) ^ D - 1) ((u : ℝ) ^ D + 1) ∧
      (P.map (Polynomial.evalRingHom (u : ℝ))).derivative.eval (ξ₁ u) = 0 := by
    refine ⟨fun u => if h : max U₀ 2 ≤ u then (hroots u h).2.choose else 0, fun u hu => ?_⟩
    simp only [hu, ↓reduceDIte]
    exact (hroots u hu).2.choose_spec
  obtain ⟨ξ₀, hξ₀⟩ := hseq0
  obtain ⟨ξ₁, hξ₁⟩ := hseq1
  -- Key limit lemma: for any sequence `ξ u` with `|ξ u - u^D| ≤ 1` eventually and any `k ∈ P.support`,
  -- `(c_k(u) * (ξ u)^k) / u^E → if e k = E then (c_k).leadingCoeff else 0`.
  have hterm_lim : ∀ (ξ : ℕ → ℝ),
      (∀ u : ℕ, max U₀ 2 ≤ u → |(ξ u) - (u : ℝ) ^ D| ≤ 1) →
      ∀ (k j : ℕ), k ∈ P.support → j ≤ k →
        Tendsto (fun u : ℕ => ((P.coeff k).eval (u : ℝ) * (ξ u) ^ (k - j)) / (u : ℝ) ^ (E - j * D))
          atTop (𝓝 (if e k = E then (P.coeff k).leadingCoeff else 0)) := by
    intro ξ hξ k j hk hjk
    have hck_ne : P.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
    set d : ℕ := (P.coeff k).natDegree
    have hrat_lim : Tendsto (fun u : ℕ => ξ u / (u : ℝ) ^ D) atTop (𝓝 1) := by
      have hsub : Tendsto (fun u : ℕ => (ξ u - (u : ℝ) ^ D) / (u : ℝ) ^ D) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun u : ℕ => (1 : ℝ) / (u : ℝ) ^ D) ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop (max U₀ 2)] with u hu
          have hu_pos : (0 : ℝ) < (u : ℝ) ^ D := by
            have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hu
            positivity
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hu_pos]
          exact div_le_div_of_nonneg_right (hξ u hu) (le_of_lt hu_pos)
        · have ht : Tendsto (fun u : ℕ => ((u : ℝ) ^ D)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega : D ≠ 0)).comp tendsto_natCast_atTop_atTop)
          simpa [one_div] using ht
      have h1 : Tendsto (fun u : ℕ => (ξ u - (u : ℝ) ^ D) / (u : ℝ) ^ D + 1) atTop (𝓝 (0 + 1)) :=
        hsub.add tendsto_const_nhds
      rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (max U₀ 2)] with u hu
      have hu_ne : (u : ℝ) ^ D ≠ 0 := by
        have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hu
        positivity
      field_simp [hu_ne]; ring
    have hpoly_lim : Tendsto (fun u : ℕ => (P.coeff k).eval (u : ℝ) / (u : ℝ) ^ d) atTop
        (𝓝 (P.coeff k).leadingCoeff) := by
      have hexp : ∀ u : ℕ, 1 ≤ u →
          (P.coeff k).eval (u : ℝ) / (u : ℝ) ^ d =
          ∑ i ∈ Finset.range (d + 1), (P.coeff k).coeff i * ((u : ℝ) ^ (d - i))⁻¹ := by
        intro u hu
        have hu_ne : (u : ℝ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
        rw [Polynomial.eval_eq_sum_range' (by omega : (P.coeff k).natDegree < d + 1), Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [div_eq_mul_inv, mul_assoc]
        congr 1
        have hpow : (u : ℝ) ^ d = (u : ℝ) ^ i * (u : ℝ) ^ (d - i) := by
          rw [← pow_add, Nat.add_sub_of_le hid]
        rw [hpow]
        field_simp [hu_ne]
      have hsum_lim : Tendsto (fun u : ℕ => ∑ i ∈ Finset.range (d + 1),
          (P.coeff k).coeff i * ((u : ℝ) ^ (d - i))⁻¹) atTop
          (𝓝 (∑ i ∈ Finset.range (d + 1), if i = d then (P.coeff k).coeff i else 0)) := by
        refine tendsto_finset_sum_real _ _ _ (fun i hi => ?_)
        have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hEq : i = d
        · subst hEq; simp
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hEq)]
          have hpos : d - i ≠ 0 := by omega
          have h0 : Tendsto (fun u : ℕ => ((u : ℝ) ^ (d - i))⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hpos).comp tendsto_natCast_atTop_atTop)
          simpa using h0.const_mul ((P.coeff k).coeff i)
      have hsum_val : (∑ i ∈ Finset.range (d + 1), if i = d then (P.coeff k).coeff i else 0) =
          (P.coeff k).leadingCoeff := by
        rw [Finset.sum_ite_eq' _ d]
        simp only [Finset.mem_range, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte]
        rfl
      rw [hsum_val] at hsum_lim
      exact hsum_lim.congr' (by filter_upwards [Filter.eventually_ge_atTop 1] with u hu; exact (hexp u hu).symm)
    have he_le : e k ≤ E := hkmax_le k hk
    have hjD_le : j * D ≤ E := by
      have : j * D ≤ k * D := Nat.mul_le_mul_right D hjk
      have : k * D ≤ e k := Nat.le_add_left _ _
      omega
    have hpow_lim : Tendsto (fun u : ℕ => ((ξ u / (u : ℝ) ^ D) ^ (k - j))) atTop (𝓝 1) := by
      simpa using hrat_lim.pow (k - j)
    have hprod_lim : Tendsto (fun u : ℕ =>
        ((P.coeff k).eval (u : ℝ) / (u : ℝ) ^ d) * ((ξ u / (u : ℝ) ^ D) ^ (k - j)))
        atTop (𝓝 ((P.coeff k).leadingCoeff)) := by
      simpa using hpoly_lim.mul hpow_lim
    by_cases heq : e k = E
    · rw [ite_eq_left_iff.mpr (fun h => absurd heq h)]
      refine hprod_lim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with u hu
      have hu_ne : (u : ℝ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
      have hexp_eq : d + D * (k - j) = E - j * D := by
        have h1 : d + k * D = E := heq
        have h2 : D * (k - j) + j * D = k * D := by
          rw [mul_comm D (k - j), ← Nat.add_mul, Nat.sub_add_cancel hjk]
        omega
      rw [div_pow, ← pow_mul, div_mul_div_comm, ← pow_add, hexp_eq]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
      have hgap : 0 < E - e k := by omega
      have hinv : Tendsto (fun u : ℕ => ((u : ℝ) ^ (E - e k))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
      have hzero : Tendsto (fun u : ℕ =>
          (((P.coeff k).eval (u : ℝ) / (u : ℝ) ^ d) * ((ξ u / (u : ℝ) ^ D) ^ (k - j))) *
            ((u : ℝ) ^ (E - e k))⁻¹) atTop (𝓝 0) := by
        simpa using hprod_lim.mul hinv
      refine hzero.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with u hu
      have hu_ne : (u : ℝ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
      have hexp_eq : d + D * (k - j) + (E - e k) = E - j * D := by
        have h1 : d + k * D = e k := rfl
        have h2 : D * (k - j) + j * D = k * D := by
          rw [mul_comm D (k - j), ← Nat.add_mul, Nat.sub_add_cancel hjk]
        omega
      rw [div_pow, ← pow_mul, div_mul_div_comm, ← pow_add, ← div_eq_mul_inv, div_div, ← pow_add, hexp_eq]
  -- Deduce `∑_{k ∈ S_top} leadingCoeff(c_k) = 0` from `P_u(ξ₀ u) = 0`
  have hR1 : ∑ k ∈ S_top, (P.coeff k).leadingCoeff = 0 := by
    have hξ0_abs : ∀ u : ℕ, max U₀ 2 ≤ u → |ξ₀ u - (u : ℝ) ^ D| ≤ 1 := fun u hu => by
      have ⟨h1, h2⟩ := (hξ₀ u hu).1; rw [abs_le]; constructor <;> linarith
    have hsum_lim : Tendsto (fun u : ℕ =>
        ∑ k ∈ P.support, ((P.coeff k).eval (u : ℝ) * (ξ₀ u) ^ k) / (u : ℝ) ^ E) atTop
        (𝓝 (∑ k ∈ P.support, if e k = E then (P.coeff k).leadingCoeff else 0)) := by
      refine tendsto_finset_sum_real _ _ _ (fun k hk => ?_)
      simpa using hterm_lim ξ₀ hξ0_abs k 0 hk (Nat.zero_le k)
    have hev0 : ∀ᶠ u : ℕ in atTop,
        (∑ k ∈ P.support, ((P.coeff k).eval (u : ℝ) * (ξ₀ u) ^ k) / (u : ℝ) ^ E) = 0 := by
      filter_upwards [Filter.eventually_ge_atTop (max U₀ 2)] with u hu
      rw [← Finset.sum_div]
      have heval : (∑ k ∈ P.support, (P.coeff k).eval (u : ℝ) * (ξ₀ u) ^ k) =
          (P.map (Polynomial.evalRingHom (u : ℝ))).eval (ξ₀ u) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]
        rfl
      rw [heval, (hξ₀ u hu).2, zero_div]
    have hlim0 : Tendsto (fun u : ℕ =>
        ∑ k ∈ P.support, ((P.coeff k).eval (u : ℝ) * (ξ₀ u) ^ k) / (u : ℝ) ^ E) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm)
    have heq0 := tendsto_nhds_unique hsum_lim hlim0
    rwa [Finset.sum_filter]
  -- Deduce `∑_{k ∈ S_top} k * leadingCoeff(c_k) = 0` from `P_u'(ξ₁ u) = 0`
  have hR'1 : ∑ k ∈ S_top, (k : ℝ) * (P.coeff k).leadingCoeff = 0 := by
    have hξ1_abs : ∀ u : ℕ, max U₀ 2 ≤ u → |ξ₁ u - (u : ℝ) ^ D| ≤ 1 := fun u hu => by
      have ⟨h1, h2⟩ := (hξ₁ u hu).1; rw [abs_le]; constructor <;> linarith
    have hsum_lim : Tendsto (fun u : ℕ =>
        ∑ k ∈ P.support, (k : ℝ) * (((P.coeff k).eval (u : ℝ) * (ξ₁ u) ^ (k - 1)) / (u : ℝ) ^ (E - D))) atTop
        (𝓝 (∑ k ∈ P.support, (k : ℝ) * (if e k = E then (P.coeff k).leadingCoeff else 0))) := by
      refine tendsto_finset_sum_real _ _ _ (fun k hk => ?_)
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simpa only [one_mul] using (hterm_lim ξ₁ hξ1_abs k 1 hk (Nat.pos_of_ne_zero hk0)).const_mul (k : ℝ)
    have hev0 : ∀ᶠ u : ℕ in atTop,
        (∑ k ∈ P.support, (k : ℝ) * (((P.coeff k).eval (u : ℝ) * (ξ₁ u) ^ (k - 1)) / (u : ℝ) ^ (E - D))) = 0 := by
      filter_upwards [Filter.eventually_ge_atTop (max U₀ 2)] with u hu
      have hfact : (∑ k ∈ P.support, (k : ℝ) * (((P.coeff k).eval (u : ℝ) * (ξ₁ u) ^ (k - 1)) / (u : ℝ) ^ (E - D))) =
          (∑ k ∈ P.support, (k : ℝ) * (P.coeff k).eval (u : ℝ) * (ξ₁ u) ^ (k - 1)) / (u : ℝ) ^ (E - D) := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; ring
      rw [hfact]
      have hderiv : (∑ k ∈ P.support, (k : ℝ) * (P.coeff k).eval (u : ℝ) * (ξ₁ u) ^ (k - 1)) =
          (P.map (Polynomial.evalRingHom (u : ℝ))).derivative.eval (ξ₁ u) := by
        set Pu : Polynomial ℝ := P.map (Polynomial.evalRingHom (u : ℝ))
        have h1 : Pu.derivative.eval (ξ₁ u) =
            ∑ k ∈ Finset.range (P.natDegree + 1), (k : ℝ) * Pu.coeff k * (ξ₁ u) ^ (k - 1) := by
          have hdeg_le : Pu.derivative.natDegree < P.natDegree + 1 := by
            have hd1 : Pu.derivative.natDegree ≤ Pu.natDegree - 1 := Polynomial.natDegree_derivative_le Pu
            have hd2 : Pu.natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
            omega
          rw [Polynomial.eval_eq_sum_range' hdeg_le]
          rw [Finset.sum_range_succ' (fun k => (k : ℝ) * Pu.coeff k * (ξ₁ u) ^ (k - 1)) P.natDegree]
          simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
          rw [Finset.sum_range_succ]
          have hlast : Pu.derivative.coeff P.natDegree = 0 := by
            rw [Polynomial.coeff_derivative]
            have hgt : Pu.natDegree < P.natDegree + 1 :=
              Nat.lt_succ_of_le Polynomial.natDegree_map_le
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
          rw [hlast, zero_mul, add_zero]
          apply Finset.sum_congr rfl
          intro i _
          rw [Polynomial.coeff_derivative]
          push_cast; ring
        rw [h1]
        rw [← Finset.sum_subset (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk)))]
        · apply Finset.sum_congr rfl; intro k _; simp [Pu, Polynomial.coeff_map]
        · intro k _ hnot
          have hck : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hnot
          simp [Pu, Polynomial.coeff_map, hck]
      rw [hderiv, (hξ₁ u hu).2, zero_div]
    have hlim0 : Tendsto (fun u : ℕ =>
        ∑ k ∈ P.support, (k : ℝ) * (((P.coeff k).eval (u : ℝ) * (ξ₁ u) ^ (k - 1)) / (u : ℝ) ^ (E - D)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm)
    have heq0 := tendsto_nhds_unique hsum_lim hlim0
    have hrew : (∑ k ∈ P.support, (k : ℝ) * (if e k = E then (P.coeff k).leadingCoeff else 0)) =
        ∑ k ∈ S_top, (k : ℝ) * (P.coeff k).leadingCoeff := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
    rwa [← hrew]
  -- Now `S_top` cannot have `max - min ≤ 1`, because `∑ α_k = 0` and `∑ k α_k = 0` with `α_k ≠ 0`!
  set a : ℕ := S_top.min' hStop_ne
  set c : ℕ := S_top.max' hStop_ne
  have ha_mem : a ∈ S_top := Finset.min'_mem S_top hStop_ne
  have hc_mem : c ∈ S_top := Finset.max'_mem S_top hStop_ne
  have hca : 2 ≤ c - a := by
    by_contra hlt
    have hle1 : c ≤ a + 1 := by
      have : a ≤ c := Finset.min'_le S_top c hc_mem
      omega
    have hsub : S_top ⊆ {a, a + 1} := by
      intro k hk
      have h1 : a ≤ k := Finset.min'_le S_top k hk
      have h2 : k ≤ c := Finset.le_max' S_top k hk
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hsum1 : ∑ k ∈ S_top, ((k : ℝ) - (a : ℝ)) * (P.coeff k).leadingCoeff = 0 := by
      have : (∑ k ∈ S_top, ((k : ℝ) - (a : ℝ)) * (P.coeff k).leadingCoeff) =
          (∑ k ∈ S_top, (k : ℝ) * (P.coeff k).leadingCoeff) - (a : ℝ) * (∑ k ∈ S_top, (P.coeff k).leadingCoeff) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [this, hR'1, hR1, mul_zero, sub_zero]
    by_cases ha1 : a + 1 ∈ S_top
    · have hStop_eq : S_top = {a, a + 1} := by
        apply Finset.Subset.antisymm hsub
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      rw [hStop_eq, Finset.sum_pair (by omega : a ≠ a + 1)] at hsum1
      have hlc_ne : (P.coeff (a + 1)).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp (Finset.mem_filter.mp ha1).1)
      have h0 : (P.coeff (a + 1)).leadingCoeff = 0 := by push_cast at hsum1; linarith
      exact hlc_ne h0
    · have hStop_eq : S_top = {a} := by
        apply Finset.Subset.antisymm
        · intro k hk
          have := hsub hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl
          · rfl
          · exact absurd hk ha1
        · exact Finset.singleton_subset_iff.mpr ha_mem
      rw [hStop_eq, Finset.sum_singleton] at hR1
      have hlc_ne : (P.coeff a).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp (Finset.mem_filter.mp ha_mem).1)
      exact hlc_ne hR1
  -- Finally, `e a = E = e c` and `deg(c_a) + a ≤ r + 3` give `2 * D ≤ (c - a) * D ≤ r + 3`!
  have hea : (P.coeff a).natDegree + a * D = E := (Finset.mem_filter.mp ha_mem).2
  have hec : (P.coeff c).natDegree + c * D = E := (Finset.mem_filter.mp hc_mem).2
  have hdega : (P.coeff a).natDegree + a ≤ r + 3 :=
    hdeg a (Polynomial.mem_support_iff.mp (Finset.mem_filter.mp ha_mem).1)
  have h2D : 2 * D ≤ (c - a) * D := Nat.mul_le_mul_right D hca
  have hac_le : a ≤ c := Finset.min'_le S_top c hc_mem
  have hmul_sub : (c - a) * D + a * D = c * D := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hac_le]
  omega

end Theorem2_4_Ceiling

end CubicBeyondMinimization.Part1.Bridges
