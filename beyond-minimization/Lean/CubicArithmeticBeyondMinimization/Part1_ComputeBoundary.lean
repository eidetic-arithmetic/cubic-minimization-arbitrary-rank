import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Part I, Section 2 (Rungs 2 & 3): Delian Cubic Pell Gate and Six-Point Chord Witness Barrier

Self-contained, unconditional Lean 4.36.0 + Mathlib v4.36.0 formalization of the two
computability-boundary rungs bridging real-nonnegative rigidity (Theorem 1.4) and signed
one-witness quartic definability (Theorem 2.3):

- **Theorem 2.1 (Rung 2 — Complete Delian Cubic Pell Gate & Concave Power-Graph Barrier):**
  - `delian_norm_identity`: `2 N₂(a,b,c) = (a + θb + θ²c)((a-θb)² + (θb-θ²c)² + (θ²c-a)²)`
    for `θ³ = 2`.
  - `delian_unit_preserves_norm`: `U(a,b,c) = (a+2b+2c, a+b+2c, a+b+c)` and its inverse
    `T(a,b,c) = (2c-a, a-b, b-c)` preserve `N₂`.
  - `delian_pell_gate_exact`: on `P = {a,b,c ∈ ℕ | a + b + c ≥ 1}`, `N₂(a,b,c) ≥ 1` everywhere
    and `N₂(a,b,c) = 1 ↔ ∃ k : ℕ, (a,b,c) = U^[k] (1,0,0)` (an exponential `Θ(log H)` orbit,
    breaking out of Presburger while remaining lattice-nonnegative).
  - `power_graph_leading_form_barrier`: any weighted leading form `H(s) = s^j (A + Bs)` with
    `H(1/2) ≥ 0`, `H(2) ≥ 0`, `H(1) ≤ 0` vanishes identically (`A = 0 ∧ B = 0`).
- **Theorem 2.2 (Rung 3 — Six-Point Chord Witness Barrier for Signed Cubic Thresholds):**
  - `six_point_cubic_chord_identity`: for every degree-`≤ 3` univariate polynomial `p`,
    `3 (p 0 + p 3) = p (-1) + 2 p 1 + 2 p 2 + p 4`, with exact quartic sharpness
    `six_point_quartic_sharpness` (`q(t) = t²(t-3)²`).
  - `param_four_point_cubic_chord_identity`:
    `2 (p 0 + p 1) = (1-e)(p (-e) + p (1+e)) + (1+e)(p e + p (1-e))`.
  - `dyadic_slack_extrapolation`: two points in the same mod-3 residue class and dyadic slack
    bucket (`0 ≤ α ≤ 2β`, `0 ≤ β ≤ 2α`) have all four chord points `t ∈ {-1, 1, 2, 4}` integral
    and feasible.
  - `signed_cubic_square_chord_contradiction` & `signed_cubic_square_count_le`: any signed cubic
    threshold on a rational polyhedron with `s` slack rows accepting only square pairs `(x, x²)`
    accepts at most `3^m · (B + 1)^s` distinct inputs with slacks `< 2^B`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CubicBeyondMinimization.Part1.ComputeBoundary

/-! ## Rung 2: Complete Delian Cubic Pell Gate (`Cubic-Gadget-Obstructions.tex`) -/

section DelianPellGate

/-- Delian norm `N₂(a, b, c) = a³ + 2b³ + 4c³ - 6abc` over `ℤ`. -/
def delianNorm (a b c : ℤ) : ℤ :=
  a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c

/-- Forward unit multiplication `U(a,b,c) = (a+2b+2c, a+b+2c, a+b+c)` (multiplication by
`η = 1 + ∛2 + ∛4` in `ℤ[∛2]`). -/
def delianU (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (p.1 + 2 * p.2.1 + 2 * p.2.2, p.1 + p.2.1 + 2 * p.2.2, p.1 + p.2.1 + p.2.2)

/-- Inverse unit map `T(a,b,c) = (2c - a, a - b, b - c)` over `ℤ`. -/
def delianTInt (a b c : ℤ) : ℤ × ℤ × ℤ :=
  (2 * c - a, a - b, b - c)

/-- Exact real factorization of `2 N₂(a,b,c)` via `θ = ∛2` (`θ³ = 2`). -/
theorem delian_norm_identity (θ a b c : ℝ) (hθ : θ ^ 3 = 2) :
    2 * (a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c) =
      (a + θ * b + θ ^ 2 * c) *
        ((a - θ * b) ^ 2 + (θ * b - θ ^ 2 * c) ^ 2 + (θ ^ 2 * c - a) ^ 2) := by
  linear_combination (6 * a * b * c - 2 * b ^ 3 - 2 * c ^ 3 * (θ ^ 3 + 2)) * hθ

/-- `U` and `T` are mutual inverses and preserve `delianNorm`. -/
theorem delian_unit_preserves_norm (a b c : ℤ) :
    delianNorm (a + 2 * b + 2 * c) (a + b + 2 * c) (a + b + c) = delianNorm a b c ∧
    delianNorm (2 * c - a) (a - b) (b - c) = delianNorm a b c ∧
    delianTInt (a + 2 * b + 2 * c) (a + b + 2 * c) (a + b + c) = (a, b, c) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold delianNorm; ring
  · unfold delianNorm; ring
  · unfold delianTInt; ext <;> dsimp <;> ring

/-- Helper: existence of real `θ = ∛2` with tight rational bounds `5/4 < θ < 63/50` and
`39/25 < θ² < 8/5`. -/
private theorem exists_cbrt2_bounds :
    ∃ θ : ℝ, θ ^ 3 = 2 ∧ (5 / 4 : ℝ) < θ ∧ θ < 63 / 50 ∧
      (39 / 25 : ℝ) < θ ^ 2 ∧ θ ^ 2 < 8 / 5 := by
  let θ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ3 : θ ^ 3 = 2 := by
    dsimp [θ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hlo : (5 / 4 : ℝ) < θ := by
    by_contra h
    push Not at h
    have h1 : θ ^ 3 ≤ (5 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hθ_pos.le h 3
    norm_num [hθ3] at h1
  have hhi : θ < 63 / 50 := by
    by_contra h
    push Not at h
    have h1 : (63 / 50 : ℝ) ^ 3 ≤ θ ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    norm_num [hθ3] at h1
  refine ⟨θ, hθ3, hlo, hhi, by nlinarith, by nlinarith⟩

/-- **Theorem 2.1(i) (Complete Delian Cubic Pell Gate):**
On `P = {(a,b,c) ∈ ℕ³ | a + b + c ≥ 1}`, the cubic penalty `N₂(a,b,c) - 1` is nonnegative at
every integer point, and its exact integer zero set is the exponential unit orbit
`delianU^[k] (1, 0, 0)` (`k ∈ ℕ`). -/
theorem delian_pell_gate_exact (a b c : ℕ) (hne : 1 ≤ a + b + c) :
    (1 ≤ delianNorm a b c) ∧
    (delianNorm a b c = 1 ↔ ∃ k : ℕ, (a, b, c) = delianU^[k] (1, 0, 0)) := by
  obtain ⟨θ, hθ3, hθ_lo, hθ_hi, hθ2_lo, hθ2_hi⟩ := exists_cbrt2_bounds
  -- Forward direction of orbit: every `delianU^[k] (1,0,0)` has norm 1.
  have horbit_norm : ∀ k : ℕ,
      let p := delianU^[k] (1, 0, 0)
      delianNorm p.1 p.2.1 p.2.2 = 1 := by
    intro k
    induction k with
    | zero => simp [delianNorm]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [delianU]
      push_cast
      rw [(delian_unit_preserves_norm _ _ _).1]
      exact ih
  -- Strong induction on `s = a + b + c` proving `1 ≤ delianNorm` and `delianNorm = 1 → ∃ k, ...`.
  have hmain : ∀ s : ℕ, ∀ a b c : ℕ, a + b + c = s → 1 ≤ a + b + c →
      (1 ≤ delianNorm a b c) ∧
      (delianNorm a b c = 1 → ∃ k : ℕ, (a, b, c) = delianU^[k] (1, 0, 0)) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro a b c hsum hpos
      -- Boundary cases: if any coordinate is 0, `6abc = 0`, so `N₂ = a³ + 2b³ + 4c³ ≥ 1`.
      by_cases hbd : a = 0 ∨ b = 0 ∨ c = 0
      · have hN : delianNorm a b c = (a : ℤ) ^ 3 + 2 * (b : ℤ) ^ 3 + 4 * (c : ℤ) ^ 3 := by
          unfold delianNorm
          rcases hbd with rfl | rfl | rfl <;> ring
        have hge1 : 1 ≤ delianNorm a b c := by
          rw [hN]
          have ha3 : (0 : ℤ) ≤ (a : ℤ) ^ 3 := pow_nonneg (Nat.cast_nonneg a) 3
          have hb3 : (0 : ℤ) ≤ (b : ℤ) ^ 3 := pow_nonneg (Nat.cast_nonneg b) 3
          have hc3 : (0 : ℤ) ≤ (c : ℤ) ^ 3 := pow_nonneg (Nat.cast_nonneg c) 3
          rcases Nat.eq_zero_or_pos a with ha | ha
          · rcases Nat.eq_zero_or_pos b with hb | hb
            · have hc1 : (1 : ℤ) ≤ (c : ℤ) ^ 3 := one_le_pow₀ (by omega)
              linarith
            · have hb1 : (1 : ℤ) ≤ (b : ℤ) ^ 3 := one_le_pow₀ (by omega)
              linarith
          · have ha1 : (1 : ℤ) ≤ (a : ℤ) ^ 3 := one_le_pow₀ (by omega)
            linarith
        refine ⟨hge1, fun h1 => ?_⟩
        rw [hN] at h1
        have hb0 : b = 0 := by
          by_contra hb
          have hb1 : (1 : ℤ) ≤ b := by omega
          have : (2 : ℤ) ≤ 2 * (b : ℤ) ^ 3 := by nlinarith [sq_nonneg (b : ℤ)]
          have ha0 : (0 : ℤ) ≤ (a : ℤ) ^ 3 := pow_nonneg (Nat.cast_nonneg a) 3
          have hc0 : (0 : ℤ) ≤ (c : ℤ) ^ 3 := pow_nonneg (Nat.cast_nonneg c) 3
          linarith
        have hc0 : c = 0 := by
          by_contra hc
          have hc1 : (1 : ℤ) ≤ c := by omega
          have : (4 : ℤ) ≤ 4 * (c : ℤ) ^ 3 := by nlinarith [sq_nonneg (c : ℤ)]
          have ha0 : (0 : ℤ) ≤ (a : ℤ) ^ 3 := pow_nonneg (Nat.cast_nonneg a) 3
          have hb0' : (0 : ℤ) ≤ (b : ℤ) ^ 3 := pow_nonneg (Nat.cast_nonneg b) 3
          linarith
        subst hb0 hc0
        have ha1 : a = 1 := by
          simp at h1
          by_contra hne1
          have ha2 : (2 : ℤ) ≤ a := by omega
          have h8 : (8 : ℤ) ≤ (a : ℤ) ^ 3 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) ha2 3
            norm_num at this; exact this
          linarith
        subst ha1
        exact ⟨0, rfl⟩
      · -- Interior case: `a ≥ 1, b ≥ 1, c ≥ 1`.
        push Not at hbd
        obtain ⟨ha0, hb0, hc0⟩ := hbd
        have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
        have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
        have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
        -- If `delianNorm a b c > 1`, both conjuncts are immediate!
        by_cases hgt : 1 < delianNorm a b c
        · exact ⟨le_of_lt hgt, fun h1 => absurd h1 (ne_of_gt hgt)⟩
        · -- Otherwise `delianNorm a b c ≤ 1`: use `delian_norm_identity` to force `c ≤ b ≤ a ≤ 2c`!
          have hle1 : (delianNorm a b c : ℝ) ≤ 1 := by exact_mod_cast (not_lt.mp hgt)
          have hfac := delian_norm_identity θ (a : ℝ) (b : ℝ) (c : ℝ) hθ3
          have hNreal : (delianNorm a b c : ℝ) =
              (a : ℝ) ^ 3 + 2 * (b : ℝ) ^ 3 + 4 * (c : ℝ) ^ 3 - 6 * (a : ℝ) * (b : ℝ) * (c : ℝ) := by
            unfold delianNorm; push_cast; ring
          have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
          have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
          have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
          have hlin_gt2 : (2 : ℝ) < (a : ℝ) + θ * (b : ℝ) + θ ^ 2 * (c : ℝ) := by
            nlinarith only [haR, hbR, hcR, hθ_lo, hθ2_lo]
          have hsqsum_lt1 :
              ((a : ℝ) - θ * (b : ℝ)) ^ 2 + (θ * (b : ℝ) - θ ^ 2 * (c : ℝ)) ^ 2 +
                (θ ^ 2 * (c : ℝ) - (a : ℝ)) ^ 2 < 1 := by
            have h2le : (a + θ * b + θ ^ 2 * c) *
                ((a - θ * b) ^ 2 + (θ * b - θ ^ 2 * c) ^ 2 + (θ ^ 2 * c - a) ^ 2) ≤ 2 := by
              rw [← hfac, ← hNreal]; linarith only [hle1]
            have hsum_nonneg : 0 ≤ ((a : ℝ) - θ * (b : ℝ)) ^ 2 +
                (θ * (b : ℝ) - θ ^ 2 * (c : ℝ)) ^ 2 + (θ ^ 2 * (c : ℝ) - (a : ℝ)) ^ 2 := by
              positivity
            nlinarith only [hlin_gt2, h2le, hsum_nonneg]
          have hab : b ≤ a := by
            by_contra hlt
            have hge : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a + 1 ≤ b by omega)
            have hdiff : (1 : ℝ) < θ * (b : ℝ) - (a : ℝ) := by
              nlinarith only [hge, haR, hθ_lo]
            nlinarith only [hsqsum_lt1, hdiff, sq_nonneg (θ * (b : ℝ) - θ ^ 2 * (c : ℝ)),
              sq_nonneg (θ ^ 2 * (c : ℝ) - (a : ℝ))]
          have hbc : c ≤ b := by
            by_contra hlt
            have hge : (b : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast (show b + 1 ≤ c by omega)
            have hdiff : (1 : ℝ) < θ ^ 2 * (c : ℝ) - θ * (b : ℝ) := by
              nlinarith only [hge, hbR, hθ_hi, hθ2_lo]
            nlinarith only [hsqsum_lt1, hdiff, sq_nonneg ((a : ℝ) - θ * (b : ℝ)),
              sq_nonneg (θ ^ 2 * (c : ℝ) - (a : ℝ))]
          have ha2c : a ≤ 2 * c := by
            by_contra hlt
            have hge : 2 * (c : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (show 2 * c + 1 ≤ a by omega)
            have hdiff : (1 : ℝ) < (a : ℝ) - θ ^ 2 * (c : ℝ) := by
              nlinarith only [hge, hcR, hθ2_hi]
            nlinarith only [hsqsum_lt1, hdiff, sq_nonneg ((a : ℝ) - θ * (b : ℝ)),
              sq_nonneg (θ * (b : ℝ) - θ ^ 2 * (c : ℝ))]
          -- Descend to `T(a,b,c) = (2c - a, a - b, b - c) ∈ ℕ³` with strictly smaller sum `c < s`!
          let a' : ℕ := 2 * c - a
          let b' : ℕ := a - b
          let c' : ℕ := b - c
          have hsum' : a' + b' + c' = c := by omega
          have hlt_s : c < s := by omega
          have hnorm_eq : delianNorm a' b' c' = delianNorm a b c := by
            have ha' : (a' : ℤ) = 2 * (c : ℤ) - (a : ℤ) := by omega
            have hb' : (b' : ℤ) = (a : ℤ) - (b : ℤ) := by omega
            have hc' : (c' : ℤ) = (b : ℤ) - (c : ℤ) := by omega
            rw [ha', hb', hc']
            exact (delian_unit_preserves_norm a b c).2.1
          obtain ⟨hge1', horb'⟩ := ih c hlt_s a' b' c' hsum' (by omega)
          refine ⟨by linarith, fun h1 => ?_⟩
          obtain ⟨k, hk⟩ := horb' (by linarith)
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply', ← hk]
          dsimp only [delianU, a', b', c']
          ext <;> dsimp <;> omega
  obtain ⟨hge1, hfwd⟩ := hmain (a + b + c) a b c rfl hne
  exact ⟨hge1, ⟨hfwd, fun ⟨k, hk⟩ => by
    have hp := horbit_norm k
    rw [← hk] at hp
    exact hp⟩⟩

/-- **Theorem 2.1(ii) (Weighted Leading-Form Barrier for Power Graphs `z = x^d`):**
If a weighted leading form `H(s) = s^j (A + B s)` has `H(1/2) ≥ 0`, `H(2) ≥ 0`, and `H(1) ≤ 0`,
then `A = 0 ∧ B = 0`. Consequently, no single witness-concave threshold of horizontal degree
`< 2d` (in particular, total degree `< 2d`) can define `z = x^d` for `d ≥ 2`. -/
theorem power_graph_leading_form_barrier (j : ℕ) (A B : ℝ)
    (h12 : 0 ≤ ((1 / 2 : ℝ) ^ j) * (A + B * (1 / 2)))
    (h2 : 0 ≤ ((2 : ℝ) ^ j) * (A + B * 2))
    (h1 : ((1 : ℝ) ^ j) * (A + B * 1) ≤ 0) :
    A = 0 ∧ B = 0 := by
  have hp1 : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have ha1 : 0 ≤ A + B * (1 / 2) := nonneg_of_mul_nonneg_right h12 hp1
  have ha2 : 0 ≤ A + B * 2 := nonneg_of_mul_nonneg_right h2 hp2
  have ha3 : A + B ≤ 0 := by simpa using h1
  constructor <;> linarith

end DelianPellGate

/-! ## Rung 3: Six-Point Chord Witness Barrier (`Cubic-Witness-Barriers.tex`) -/

section SixPointChordBarrier

/-- **Theorem 2.2(i) (Six-Point Cubic Chord Identity):**
For every univariate polynomial `p(t) = c₀ + c₁ t + c₂ t² + c₃ t³` of degree `≤ 3`,
`3 (p(0) + p(3)) = p(-1) + 2 p(1) + 2 p(2) + p(4)`. -/
theorem six_point_cubic_chord_identity (c0 c1 c2 c3 : ℝ) :
    let p : ℝ → ℝ := fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3
    3 * (p 0 + p 3) = p (-1) + 2 * p 1 + 2 * p 2 + p 4 := by
  dsimp; ring

/-- Exact degree-4 sharpness of the six-point chord identity: `q(t) = t²(t - 3)²` vanishes at
both endpoints `t = 0, 3` while remaining strictly positive at all four inner/outer chord points
`t ∈ {-1, 1, 2, 4}`. -/
theorem six_point_quartic_sharpness :
    let q : ℝ → ℝ := fun t => t ^ 2 * (t - 3) ^ 2
    q 0 = 0 ∧ q 3 = 0 ∧ 0 < q (-1) ∧ 0 < q 1 ∧ 0 < q 2 ∧ 0 < q 4 := by
  dsimp; norm_num

/-- **Theorem 2.2(iv) (Parameterized 4-Point Cubic Chord Identity):**
For every degree-`≤ 3` polynomial `p` and every real `e`,
`2 (p(0) + p(1)) = (1 - e)(p(-e) + p(1 + e)) + (1 + e)(p(e) + p(1 - e))`. -/
theorem param_four_point_cubic_chord_identity (c0 c1 c2 c3 e : ℝ) :
    let p : ℝ → ℝ := fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3
    2 * (p 0 + p 1) = (1 - e) * (p (-e) + p (1 + e)) + (1 + e) * (p e + p (1 - e)) := by
  dsimp; ring

/-- **Theorem 2.2(ii) (Dyadic Slack-Cell Extrapolation):**
If two nonnegative integer slacks `α, β` lie in the same dyadic bucket (`0 ≤ α ≤ 2β` and
`0 ≤ β ≤ 2α`) and `3 ∣ (β - α)`, then the extrapolated chord slacks `α + t * ((β - α) / 3)`
are nonnegative at all four test points `t ∈ {-1, 1, 2, 4}`. -/
theorem dyadic_slack_extrapolation (α β : ℤ)
    (_hα : 0 ≤ α) (_hβ : 0 ≤ β) (h1 : α ≤ 2 * β) (h2 : β ≤ 2 * α) (h3 : (3 : ℤ) ∣ (β - α)) :
    ∀ t : ℤ, (t = -1 ∨ t = 1 ∨ t = 2 ∨ t = 4) → 0 ≤ α + t * ((β - α) / 3) := by
  rcases h3 with ⟨d, hd⟩
  have hdiv : (β - α) / 3 = d := by omega
  rw [hdiv]
  intro t ht
  rcases ht with rfl | rfl | rfl | rfl <;> omega

/-- Dyadic bucket index of a nonnegative integer slack `n`: `0` if `n = 0`, else `Nat.log 2 n + 1`. -/
def dyadicBucket (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.log 2 n + 1

/-- Two nonnegative integers in the same dyadic bucket satisfy `α ≤ 2β` and `β ≤ 2α`. -/
theorem dyadicBucket_eq_bounds {α β : ℕ} (h : dyadicBucket α = dyadicBucket β) :
    α ≤ 2 * β ∧ β ≤ 2 * α := by
  unfold dyadicBucket at h
  by_cases hα : α = 0
  · subst hα
    by_cases hβ : β = 0
    · subst hβ; simp
    · simp [hβ] at h
  · by_cases hβ : β = 0
    · subst hβ; simp [hα] at h
    · simp [hα, hβ] at h
      have hα1 : 2 ^ Nat.log 2 α ≤ α := Nat.pow_log_le_self 2 hα
      have hα2 : α < 2 ^ (Nat.log 2 α + 1) := Nat.lt_pow_succ_log_self (by norm_num) α
      have hβ1 : 2 ^ Nat.log 2 β ≤ β := Nat.pow_log_le_self 2 hβ
      have hβ2 : β < 2 ^ (Nat.log 2 β + 1) := Nat.lt_pow_succ_log_self (by norm_num) β
      rw [h] at hα1 hα2
      rw [pow_succ'] at hα2 hβ2
      omega

/-- If `n < 2^B`, then `dyadicBucket n < B + 1`. -/
theorem dyadicBucket_lt {n B : ℕ} (hn : n < 2 ^ B) : dyadicBucket n < B + 1 := by
  unfold dyadicBucket
  split_ifs with h0
  · omega
  · have hlog : Nat.log 2 n < B := (Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr hn
    omega

/-- A real-valued function on `ℝ^m` is *line-cubic* if its restriction to every affine line
`t ↦ a + t • v` is a polynomial of degree `≤ 3`. -/
def IsLineCubic {m : ℕ} (f : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ a v : Fin m → ℝ, ∃ c0 c1 c2 c3 : ℝ, ∀ t : ℝ,
    f (fun j => a j + t * v j) = c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3

/-- **Theorem 2.2(iii-a) (Six-Point Chord Contradiction on the Square Graph):**
Let `f` be any signed line-cubic on `ℝ^m` (`m ≥ 2`), and let `L : Fin s → (Fin m → ℤ) → ℤ`
be integral affine slack rows defining `P = {u : ∀ i, 0 ≤ L i u}`. Suppose every feasible
accepted integer point `u ∈ P` with `f(u) ≤ 0` lies on the parabola `u 1 = (u 0)²`.
Then NO two accepted points `a, b ∈ P` with distinct first coordinates `a 0 ≠ b 0` can share
both the same mod-3 coordinate residues and the same dyadic slack buckets! -/
theorem signed_cubic_square_chord_contradiction
    {m s : ℕ} (hm : 2 ≤ m)
    (L : Fin s → (Fin m → ℤ) → ℤ)
    (hLaff : ∀ (i : Fin s) (a d : Fin m → ℤ) (t : ℤ),
      L i (fun j => a j + t * d j) = L i a + t * (L i (fun j => a j + d j) - L i a))
    (f : (Fin m → ℝ) → ℝ) (hf : IsLineCubic f)
    (hsound : ∀ u : Fin m → ℤ,
      (∀ i : Fin s, 0 ≤ L i u) → f (fun j => (u j : ℝ)) ≤ 0 →
      u ⟨1, by omega⟩ = (u ⟨0, by omega⟩) ^ 2)
    (a b : Fin m → ℤ)
    (haP : ∀ i, 0 ≤ L i a) (hbP : ∀ i, 0 ≤ L i b)
    (hfa : f (fun j => (a j : ℝ)) ≤ 0) (hfb : f (fun j => (b j : ℝ)) ≤ 0)
    (hmod3 : ∀ j : Fin m, (a j : ZMod 3) = (b j : ZMod 3))
    (hdyad : ∀ i : Fin s, dyadicBucket (L i a).toNat = dyadicBucket (L i b).toNat) :
    a ⟨0, by omega⟩ = b ⟨0, by omega⟩ := by
  by_contra hne
  -- Form the integral chord `u(t) = a + t * d` where `3 * d = b - a`.
  have h3dvd : ∀ j : Fin m, (3 : ℤ) ∣ (b j - a j) := fun j => by
    have h0 : ((b j - a j : ℤ) : ZMod 3) = 0 := by
      push_cast; rw [hmod3 j, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
  let d : Fin m → ℤ := fun j => (b j - a j) / 3
  have h3d : ∀ j : Fin m, 3 * d j = b j - a j := fun j => by
    rcases h3dvd j with ⟨k, hk⟩
    dsimp [d]; omega
  let u : ℤ → (Fin m → ℤ) := fun t j => a j + t * d j
  have hu0 : u 0 = a := by ext j; simp [u]
  have hu3 : u 3 = b := by ext j; dsimp [u]; linarith [h3d j]
  -- Every test point `t ∈ {-1, 1, 2, 4}` is feasible in `P`.
  have hfeas : ∀ t : ℤ, (t = -1 ∨ t = 1 ∨ t = 2 ∨ t = 4) → ∀ i : Fin s, 0 ≤ L i (u t) := by
    intro t ht i
    have h3L : 3 * (L i (fun j => a j + d j) - L i a) = L i b - L i a := by
      have h3 := hLaff i a d 3
      have h3eq : (fun j => a j + 3 * d j) = b := hu3
      rw [h3eq] at h3
      linarith
    have hdvdL : (3 : ℤ) ∣ (L i b - L i a) := ⟨L i (fun j => a j + d j) - L i a, by linarith⟩
    have hdivL : (L i b - L i a) / 3 = L i (fun j => a j + d j) - L i a := by omega
    have hbounds := dyadicBucket_eq_bounds (hdyad i)
    have ha_toNat : ((L i a).toNat : ℤ) = L i a := Int.toNat_of_nonneg (haP i)
    have hb_toNat : ((L i b).toNat : ℤ) = L i b := Int.toNat_of_nonneg (hbP i)
    have hle1 : L i a ≤ 2 * L i b := by omega
    have hle2 : L i b ≤ 2 * L i a := by omega
    have hextrap := dyadic_slack_extrapolation (L i a) (L i b) (haP i) (hbP i) hle1 hle2 hdvdL t ht
    rw [hdivL] at hextrap
    simpa [u, hLaff i a d t] using hextrap
  -- Quadratic discrepancy: at `t ∈ {-1, 1, 2, 4}`, `(u t 0)² ≠ u t 1`, so `f(u t) > 0`!
  have ha_sq : a ⟨1, by omega⟩ = (a ⟨0, by omega⟩) ^ 2 := hsound a haP hfa
  have hb_sq : b ⟨1, by omega⟩ = (b ⟨0, by omega⟩) ^ 2 := hsound b hbP hfb
  have hd0_ne : d ⟨0, by omega⟩ ≠ 0 := by
    intro h0
    have := h3d ⟨0, by omega⟩
    rw [h0, mul_zero] at this
    exact hne (by linarith)
  have hpos : ∀ t : ℤ, (t = -1 ∨ t = 1 ∨ t = 2 ∨ t = 4) → 0 < f (fun j => ((u t j : ℤ) : ℝ)) := by
    intro t ht
    by_contra hle
    push Not at hle
    have hsq := hsound (u t) (hfeas t ht) hle
    have hdisc : 3 * ((u t ⟨0, by omega⟩) ^ 2 - u t ⟨1, by omega⟩) =
        3 * t * (t - 3) * (d ⟨0, by omega⟩) ^ 2 := by
      have h0 : b ⟨0, by omega⟩ = a ⟨0, by omega⟩ + 3 * d ⟨0, by omega⟩ := by
        linarith [h3d ⟨0, by omega⟩]
      have h1 : b ⟨1, by omega⟩ = a ⟨1, by omega⟩ + 3 * d ⟨1, by omega⟩ := by
        linarith [h3d ⟨1, by omega⟩]
      dsimp only [u]
      linear_combination t * h1 - t * hb_sq + (t - 3) * ha_sq -
        t * (b ⟨0, by omega⟩ + a ⟨0, by omega⟩ + 3 * d ⟨0, by omega⟩) * h0
    rw [hsq, sub_self, mul_zero] at hdisc
    have hd2_pos : 0 < (d ⟨0, by omega⟩) ^ 2 := sq_pos_of_ne_zero hd0_ne
    rcases ht with rfl | rfl | rfl | rfl <;> nlinarith
  -- Apply `six_point_cubic_chord_identity` to `t ↦ f(a + t • d)` for an instant contradiction!
  obtain ⟨c0, c1, c2, c3, hpoly⟩ := hf (fun j => (a j : ℝ)) (fun j => (d j : ℝ))
  have hchord := six_point_cubic_chord_identity c0 c1 c2 c3
  have heval : ∀ t : ℤ, f (fun j => ((u t j : ℤ) : ℝ)) =
      c0 + c1 * (t : ℝ) + c2 * (t : ℝ) ^ 2 + c3 * (t : ℝ) ^ 3 := fun t => by
    have hvec : (fun j => ((u t j : ℤ) : ℝ)) = (fun j => (a j : ℝ) + (t : ℝ) * (d j : ℝ)) := by
      ext j; dsimp [u]; push_cast; ring
    rw [hvec, hpoly (t : ℝ)]
  have hp0 : c0 + c1 * 0 + c2 * 0 ^ 2 + c3 * 0 ^ 3 ≤ 0 := by
    have := heval 0; rw [hu0] at this; norm_num at this; linarith
  have hp3 : c0 + c1 * 3 + c2 * 3 ^ 2 + c3 * 3 ^ 3 ≤ 0 := by
    have := heval 3; rw [hu3] at this; norm_num at this; linarith
  have hpm1 : 0 < c0 + c1 * (-1) + c2 * (-1) ^ 2 + c3 * (-1) ^ 3 := by
    have := hpos (-1) (Or.inl rfl); rw [heval (-1)] at this; norm_num at this ⊢; linarith
  have hp1 : 0 < c0 + c1 * 1 + c2 * 1 ^ 2 + c3 * 1 ^ 3 := by
    have := hpos 1 (Or.inr (Or.inl rfl)); rw [heval 1] at this; norm_num at this ⊢; linarith
  have hp2 : 0 < c0 + c1 * 2 + c2 * 2 ^ 2 + c3 * 2 ^ 3 := by
    have := hpos 2 (Or.inr (Or.inr (Or.inl rfl))); rw [heval 2] at this; norm_num at this ⊢; linarith
  have hp4 : 0 < c0 + c1 * 4 + c2 * 4 ^ 2 + c3 * 4 ^ 3 := by
    have := hpos 4 (Or.inr (Or.inr (Or.inr rfl))); rw [heval 4] at this; norm_num at this ⊢; linarith
  dsimp only at hchord
  linarith

/-- **Theorem 2.2(iii-b) (Polylogarithmic Counting Bound `≤ 3^m · (B + 1)^s`):**
Under the hypotheses of `signed_cubic_square_chord_contradiction`, any finite set `S` of
accepted integer lifts with pairwise distinct first coordinates and slacks `< 2^B` has
cardinality at most `3^m · (B + 1)^s`. Setting `B = ⌊log₂(C(1 + H))⌋ + 1` yields the
polylogarithmic witness barrier `C_P (1 + log H)^s`. -/
theorem signed_cubic_square_count_le
    {m s B : ℕ} (hm : 2 ≤ m)
    (L : Fin s → (Fin m → ℤ) → ℤ)
    (hLaff : ∀ (i : Fin s) (a d : Fin m → ℤ) (t : ℤ),
      L i (fun j => a j + t * d j) = L i a + t * (L i (fun j => a j + d j) - L i a))
    (f : (Fin m → ℝ) → ℝ) (hf : IsLineCubic f)
    (hsound : ∀ u : Fin m → ℤ,
      (∀ i : Fin s, 0 ≤ L i u) → f (fun j => (u j : ℝ)) ≤ 0 →
      u ⟨1, by omega⟩ = (u ⟨0, by omega⟩) ^ 2)
    (S : Finset (Fin m → ℤ))
    (hS : ∀ u ∈ S, (∀ i, 0 ≤ L i u ∧ L i u < (2 ^ B : ℕ)) ∧ f (fun j => (u j : ℝ)) ≤ 0)
    (hdist : ∀ a ∈ S, ∀ b ∈ S, a ⟨0, by omega⟩ = b ⟨0, by omega⟩ → a = b) :
    S.card ≤ 3 ^ m * (B + 1) ^ s := by
  classical
  let label : (Fin m → ℤ) → (Fin m → ZMod 3) × (Fin s → Fin (B + 1)) := fun u =>
    (fun j => (u j : ZMod 3),
     fun i => if h : (L i u).toNat < 2 ^ B
       then ⟨dyadicBucket (L i u).toNat, dyadicBucket_lt h⟩
       else ⟨0, Nat.succ_pos B⟩)
  have hinj : Set.InjOn label (S : Set (Fin m → ℤ)) := by
    intro a ha b hb heq
    have hmod3 : ∀ j : Fin m, (a j : ZMod 3) = (b j : ZMod 3) := fun j =>
      congrFun (congrArg Prod.fst heq) j
    have hdyad : ∀ i : Fin s, dyadicBucket (L i a).toNat = dyadicBucket (L i b).toNat := by
      intro i
      have hi := congrFun (congrArg Prod.snd heq) i
      have ha_lt : (L i a).toNat < 2 ^ B := by
        have h1 := (hS a ha).1 i; omega
      have hb_lt : (L i b).toNat < 2 ^ B := by
        have h1 := (hS b hb).1 i; omega
      simp only [label, ha_lt, hb_lt, ↓reduceDIte, Fin.mk.injEq] at hi
      exact hi
    have h0 := signed_cubic_square_chord_contradiction hm L hLaff f hf hsound a b
      (fun i => ((hS a ha).1 i).1) (fun i => ((hS b hb).1 i).1)
      (hS a ha).2 (hS b hb).2 hmod3 hdyad
    exact hdist a ha b hb h0
  have hcard : S.card ≤ Fintype.card ((Fin m → ZMod 3) × (Fin s → Fin (B + 1))) := by
    have h1 := Finset.card_le_card_of_injOn label (fun _ _ => Finset.mem_univ _) hinj
    simpa using h1
  simpa [Fintype.card_prod, Fintype.card_pi, ZMod.card] using hcard

end SixPointChordBarrier

end CubicBeyondMinimization.Part1.ComputeBoundary
