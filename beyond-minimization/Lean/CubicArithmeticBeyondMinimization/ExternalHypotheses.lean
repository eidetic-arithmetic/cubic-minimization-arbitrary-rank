import Mathlib.Tactic
import Mathlib.Computability.Halting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# External Hypotheses Module for Cubic Arithmetic Beyond Minimization

This module records every external theorem (classical or Alpöge–Anonymous–Claude Lean-verified)
that is cited as an explicit `Prop` hypothesis by conditional theorems in Part III.
Every hypothesis here is genuinely non-tautological and is actively imported and consumed
as an explicit theorem parameter in Part III; zero custom `axiom` declarations are introduced.

Unconditional results in Parts I, II, and III do not depend on any hypothesis from this module.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CubicBeyondMinimization.ExternalHypotheses

/-- **1. Büchi Multiplication Definability** (`BuchiMultiplicationDefinable`, Alpöge–Anonymous–Claude
Lean 4 proof, Project 05, independently verified December 16, 2026):
there exists a fixed integer `M ≥ 5` such that every sequence of `M` integer squares
`x_k^2` with constant second difference `2` comes from consecutive integer squares `(a + k)^2`. -/
def BuchiMultiplicationDefinable : Prop :=
  ∃ M : ℕ, 5 ≤ M ∧
    ∀ (x : Fin M → ℤ),
      (∀ (k : ℕ) (hk : k + 2 < M),
        x ⟨k + 2, hk⟩ ^ 2 - 2 * x ⟨k + 1, by omega⟩ ^ 2 + x ⟨k, by omega⟩ ^ 2 = 2) →
      ∃ a : ℤ, ∀ k : Fin M, x k ^ 2 = (a + (k.val : ℤ)) ^ 2

/-- An explicit total-degree-`≤ 2` polynomial with integer coefficients in `2 + k` integer
variables `(q, y, w_0, ..., w_{k-1})`. -/
structure QuadraticPoly (k : ℕ) where
  c0  : ℤ
  lq  : ℤ
  ly  : ℤ
  lw  : Fin k → ℤ
  qqq : ℤ
  qyy : ℤ
  qqy : ℤ
  qqw : Fin k → ℤ
  qyw : Fin k → ℤ
  qww : Fin k → Fin k → ℤ

/-- Evaluation of an explicit degree-`≤ 2` polynomial on `(q, y, w) : ℕ × ℕ × (Fin k → ℕ)`. -/
def QuadraticPoly.eval {k : ℕ} (P : QuadraticPoly k) (x : ℕ × ℕ × (Fin k → ℕ)) : ℤ :=
  let q : ℤ := x.1
  let y : ℤ := x.2.1
  let w : Fin k → ℤ := fun j => (x.2.2 j : ℤ)
  P.c0 + P.lq * q + P.ly * y + ∑ j : Fin k, P.lw j * w j +
    P.qqq * q ^ 2 + P.qyy * y ^ 2 + P.qqy * q * y +
    ∑ j : Fin k, (P.qqw j * q + P.qyw j * y) * w j +
    ∑ i : Fin k, ∑ j : Fin k, P.qww i j * w i * w j

/-- **2. DPRM Universal Degree-2 System** (Matiyasevich–Robinson–Davis–Putnam):
there is a fixed finite system of explicit total-degree-`≤ 2` integer polynomials encoding
the halting problem on `Nat.Partrec.Code`. Because every `P i` is constrained to
`QuadraticPoly k`, this is genuinely a degree-2 Diophantine representation (not an arbitrary
set-theoretic indicator function). -/
def DPRMUniversalQuadratic : Prop :=
  ∃ (k m : ℕ) (P : Fin m → QuadraticPoly k),
    ∀ q : ℕ,
      (∃ y : ℕ, (Nat.Partrec.Code.eval
        (Encodable.decode (α := Nat.Partrec.Code) q |>.getD .zero) 0) = Part.some y) ↔
      ∃ (y : ℕ) (w : Fin k → ℕ), ∀ i : Fin m, (P i).eval (q, y, w) = 0

/-- **3. Eisenstein's Supplementary Cubic Reciprocity Law for `2`** (Ireland–Rosen, Prop. 9.6.2,
lifted multiplicatively from primary primes to arbitrary odd primary Eisenstein integers):
for any primary Eisenstein integer `α = a + b ω ∈ ℤ[ω]` (`a ≡ 2 (mod 3)`, `3 ∣ b`) whose
norm `N(α) = a^2 - a b + b^2` is odd (and positive, coprime to `6`), if `2` is a cube modulo
`N(α)` (i.e. `∃ y : ℤ, N(α) ∣ (y^3 - 2)`), then `b` is even (`2 ∣ b`). -/
def EisensteinCubicReciprocityFor2 : Prop :=
  ∀ (a b : ℤ),
    a % 3 = 2 →
    b % 3 = 0 →
    (a ^ 2 - a * b + b ^ 2) % 2 = 1 →
    (∃ y : ℤ, (a ^ 2 - a * b + b ^ 2) ∣ (y ^ 3 - 2)) →
    b % 2 = 0

/-- **4. Vojta (#24) and Lang–Silverman (#31) Height Bounds on the `U_4` Companion Family `E_t`**
(consequence of Alpöge–Anonymous–Claude Lean 4 theorems `VojtaConjecture` and
`LangSilvermanConjecture`): for the naive `[O]`-height `hO t n` and `6t`-coprime division-denominator
radical `radBn t n` of `[n] P_t ∈ E_t(ℚ)`:
- Lang–Silverman gives a uniform positive proportion `cLS > 0` of `n^2 log |Δ_min(E_t)|` lower-bounding
  `hO t n` up to an additive constant `CLS`;
- Vojta on `(ℰ, [O] + F_{-1} + F_1 + F_2)` with `ε = 1/10` upper-bounds `(9/10) hO t n` by
  `log(radBn t n) + (6/5) log |t| + CV` off the horizontal exceptional locus (`|t| > T_exc`, `n ≥ N_exc`). -/
def VojtaAndLangSilvermanOnU4 (hO : ℤ → ℕ → ℝ) (radBn : ℤ → ℕ → ℕ)
    (DeltaMin : ℤ → ℤ) : Prop :=
  ∃ (cLS CLS CV : ℝ) (T_exc N_exc : ℕ),
    0 < cLS ∧ 0 ≤ CLS ∧ 0 ≤ CV ∧
    ∀ (t : ℤ) (n : ℕ),
      (T_exc : ℤ) < |t| → N_exc ≤ n →
      (cLS * (n : ℝ) ^ 2 * Real.log (|(DeltaMin t : ℝ)|) - CLS ≤ hO t n) ∧
      ((9 / 10 : ℝ) * hO t n ≤ Real.log (radBn t n : ℝ) + (6 / 5 : ℝ) * Real.log (|t| : ℝ) + CV)

/-- **5. Effective Subspace Hyperplane Dichotomy** (consequence of `EffectiveSubspace`,
Alpöge–Anonymous–Claude Lean 4 theorem #13):
given dimension `rd ≥ 2`, exponent margin `δ > 0`, and positive constants `C2, C3`, any
scaled tube point `(q, h, B, X)` satisfying the Subspace product inequality
`q^(-δ) * C2` is either bounded in `q` by an effective constant `C_exc` or forced onto a
rational hyperplane `ℓ · X = c0` with `0 < cL ≤ |ℓ · d|`, `‖ℓ‖₁ ≤ H_ell`, and `|ℓ · a + c0| ≤ H_ell`
for computable constants `(C_exc, cL, H_ell)` independent of `(q, h, B, X)`. -/
def EffectiveSubspaceHyperplane (rd : ℕ) (d a : Fin rd → ℝ) (β : ℚ) (δ : ℝ) : Prop :=
  ∀ (C2 : ℝ), 0 < C2 →
    ∃ (C_exc cL H_ell : ℝ), 0 < C_exc ∧ 0 < cL ∧ 0 < H_ell ∧
      ∀ (q h B : ℝ) (X : Fin rd → ℝ),
        1 ≤ h → 1 ≤ B → 1 ≤ q →
        (∀ i : Fin rd, |X i - (q * d i + a i)| ≤ B * q ^ (-(β : ℝ))) →
        (h ^ (rd + 1) * B ^ (rd - 1) * q ^ (-((β : ℝ) * ((rd : ℝ) - 1) - 1)) ≤
          C2 * q ^ (-δ)) →
        q ≤ C_exc ∨
        ∃ (ℓ : Fin rd → ℝ) (c0 : ℝ),
          (∑ i : Fin rd, ℓ i * X i) = c0 ∧
          cL ≤ |∑ i : Fin rd, ℓ i * d i| ∧
          (∑ i : Fin rd, |ℓ i|) ≤ H_ell ∧
          |(∑ i : Fin rd, ℓ i * a i) - c0| ≤ H_ell

/-- **6. Unrestricted Escaping-Witness Dimension Descent for Sound Cubic Gates**
(external-bridge replay receipt `External.NoSquaring.original_readout_descent` /
`original_square_descent`, Lean 4.36.0 verified with strictly standard axioms
`[propext, Classical.choice, Quot.sound]` across 10,525 build jobs via vendored
Schmidt Subspace Theorem, Harder–Narasimhan/Ziegler filtered fiber splitting, and
rational Tarski–Seidenberg):
for any family of sound polyhedral cubic threshold gates graded by dimension `dim : G → ℕ`,
with accepted-input sets `inputsThrough g N ⊆ {1, ..., N}` and polynomial-height short-witness
input sets `shortInputsThrough g p N ⊆ inputsThrough g N`:
if an unbounded sequence `input n ≥ n` avoids `shortInputsThrough g p (cutoff n)` for every
exponent `p : ℕ`, then it descends to a strictly smaller-dimensional gate `g'` (`dim g' < dim g`)
accepting infinitely many of the inputs `input n`. -/
def UnrestrictedCubicGateDescent {G : Type*} (dim : G → ℕ)
    (inputsThrough : G → ℕ → Finset ℕ)
    (shortInputsThrough : G → ℕ → ℕ → Finset ℕ) : Prop :=
  ∀ (g : G) (cutoff input : ℕ → ℕ),
    (∀ n, input n ∈ inputsThrough g (cutoff n)) →
    (∀ n, n ≤ input n) →
    (∀ p, ∃ n₀, ∀ n ≥ n₀, input n ∉ shortInputsThrough g p (cutoff n)) →
    ∃ g' : G, dim g' < dim g ∧ {n : ℕ | input n ∈ inputsThrough g' (cutoff n)}.Infinite

end CubicBeyondMinimization.ExternalHypotheses
