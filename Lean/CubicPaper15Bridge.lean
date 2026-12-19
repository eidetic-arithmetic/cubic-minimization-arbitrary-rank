import CubicMinimizationAllRank
import CubicSchanuel

/-!
# Paper 15 End-to-End Bridge: Full Unassumed Arbitrary-Rank Cubic Integer Minimization

Connects the standalone Stage 1–7 quantitative/Vojta/Schanuel library (`CubicMinimizationAllRank`)
with the full 424-module kernel-verified arbitrary-rank cubic minimization development
(`ArbitraryRank/CubicSchanuel.lean`), discharging all previously assumed main steps inside this
single standalone Lake package:

- **Theorem 1.1 (`uniform_cubic_minimization_arbitrary_rank`):** Uniform Turing computability
  (`Computable f`) of exact rational cubic integer minimization in every ambient dimension and
  every recession rank, taking **only** `ComplexSchanuel` (`OAI.NumberTheory.Transcendence.schanuel`)
  and `CubicMin.EffectiveSubspace.Statement` — zero sieve-completeness, QE-oracle, or boundedness
  hypotheses.
- **Theorem 1.2 (`uniform_cubic_threshold_arbitrary_rank`):** Uniform Turing computability
  (`Computable f`) of rational threshold decidability in arbitrary rank from the same two
  mathematical inputs.
- **Theorem 1.3 (`unconditional_cubic_escape_decidable`):** Unconditional Turing computability
  of cubic integer unboundedness (escape) in arbitrary rank — zero arithmetic hypotheses.
- **Theorem 6.2 (`finite_real_sieve_sound_and_complete`):** Full soundness and completeness
  (`p.reaches z ↔ ∀ b, p.Survives A U D z b`) of the finite real sieve, proved in Lean via
  boundary flags, unequal-scale degeneration, conjugate-triple splitting, simultaneous
  boundedness, and Sturm–Tarski real quantifier elimination.
-/

set_option autoImplicit false

namespace CubicMinimizationAllRank

/-- Paper 15's `ComplexSchanuel` proposition is definitionally identical to
`CubicMin.ComplexSchanuel` (both match `OAI.NumberTheory.Transcendence.schanuel`). -/
theorem complexSchanuel_to_cubicMin (H : ComplexSchanuel) : CubicMin.ComplexSchanuel :=
  H

/-- **Theorem 1.1 (Uniform Exact Cubic Integer Minimization in Arbitrary Rank, End-to-End).**
No sieve-completeness, QE-oracle, or bounded-rescaling hypotheses: takes only
`ComplexSchanuel` and `CubicMin.EffectiveSubspace.Statement`. -/
theorem uniform_cubic_minimization_arbitrary_rank
    (H : ComplexSchanuel) (A : EffectiveSubspace.Statement) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ {n : ℕ} (q : CubicMin.Input n),
      q.correct (CubicMin.Machine.readVerdict n (f (CubicMin.Machine.packInput q))) :=
  CubicMin.ComplexSchanuel.minimize (complexSchanuel_to_cubicMin H) A

/-- **Theorem 1.2 (Uniform Rational Threshold Decidability in Arbitrary Rank, End-to-End).**
Takes only `ComplexSchanuel` and `EffectiveSubspace.Statement`. -/
theorem uniform_cubic_threshold_arbitrary_rank
    (H : ComplexSchanuel) (A : EffectiveSubspace.Statement) :
    ∃ f : ℕ → Bool, Computable f ∧ ∀ {n : ℕ} (q : CubicMin.Input n) (t : ℚ),
      f (CubicMin.Machine.packBelow q t) = true ↔ ∃ x, q.feasible x ∧ q.value x ≤ t :=
  CubicMin.ComplexSchanuel.below (complexSchanuel_to_cubicMin H) A

/-- **Theorem 1.3 (Unconditional Escape Decidability in Arbitrary Rank, End-to-End).**
Zero arithmetic hypotheses. -/
theorem unconditional_cubic_escape_decidable :
    ∃ f : ℕ → Bool, Computable f ∧ ∀ {n : ℕ} (p : CubicMin.Input n),
      f (CubicMin.Machine.packInput p) = true ↔ p.escapes :=
  CubicMin.Machine.escape_spec

/-- **Theorem 6.2 (Soundness and Completeness of the Finite Real Sieve, End-to-End).**
Re-exports `CubicMin.Input.sieve`, proving both soundness and completeness of the finite
real sieve inside this standalone Lean package. -/
theorem finite_real_sieve_sound_and_complete {n : ℕ} (p : CubicMin.Input n)
    (A : CubicMin.Galois.Listing) (U : CubicMin.Galois.Supply) {D : CubicMin.FrameAtlas}
    (hD : D.Lattice) (hb : p.bounded) (z : ℤ) :
    p.reaches z ↔ ∀ b, p.Survives A U D z b :=
  p.sieve A U hD hb z

end CubicMinimizationAllRank
