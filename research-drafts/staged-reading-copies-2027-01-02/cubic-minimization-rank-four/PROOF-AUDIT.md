# Proof Audit: Cubic Integer Minimization in Recession Rank Four

This document provides a strict claim-by-claim audit mapping every main theorem, corollary, lemma, and example in [Cubic-Integer-Minimization-in-Recession-Rank-Four.pdf](papers/cubic-minimization-rank-four/Cubic-Integer-Minimization-in-Recession-Rank-Four.pdf) to its exact verification status.

## Verification tags

- **`[L]` (Lean 4.19 kernel-verified):** Proved in Lean 4.19.0 (`leanprover/lean4:v4.19.0`, Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`) with standard transitive axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, zero `native_decide`, and zero added axioms.
- **`[W]` (Complete written proof):** Established by a complete mathematical proof in the manuscript, building on `[L]` primitives and cited external literature where noted, without a single exported end-to-end Lean theorem for the full composition.

## Claim-by-claim audit table

| Paper result | Tag | Formal artifact / proof scope |
| --- | :---: | --- |
| **Theorem A** — Unconditional exact minimization in recession rank $\le 4$ (arbitrary ambient dimension $n$) | `[L]` | `RankFourPaper.optimizer_correct`, `CubicRankFourOptimizer.solveRankFour_correct` (`Lean/Lean/RankFourPaper.lean`, `Lean/Lean/CubicRankFourOptimizer.lean`) |
| **Theorem A** — Threshold feasibility and universal strict positivity decidability | `[L]` | `RankFourPaper.threshold_correct`, `RankFourPaper.strictlyPositive_correct` (`Lean/Lean/RankFourPaper.lean`) |
| **Proposition 3.1** — Self-contained rank-$\le 3$ optimizer and strict positivity | `[L]` | `RankThreePaper.exactMinimum`, `RankThreePaper.strictPositivity`, `RankThreePaper.checkedAnswer`, `EndToEndManuscriptVerification.solveFromCoeffs_correct`, `strictlyPositiveFromCoeffs_correct` (75 modules bundled in `Lean/Lean/`) |
| **Theorem B** — Existential polynomial $\NP$ verifier ($\exists S, G \in \N[X]$) | `[L]` | `RankFourPaper.threshold_certificates`, `CubicRankFourThreshold.rankFour_threshold_in_NP` (`Lean/Lean/CubicRankFourThreshold.lean`) |
| **Theorem B** — Exact-rank-4 3SAT $\NP$-hardness reduction | `[L]` | `CubicRankFourThreshold.rankFour_threshold_NP_complete` (`Lean/Lean/CubicRankFourThreshold.lean`) |
| **Theorem B** — Explicit $O((L+1)^4)$-bit certificates and $O((L+1)^8)$ Boolean gates | `[L]` | `CubicDegreeBudget.storage_degree`, `CubicDegreeBudget.work_degree`, `CubicDegreeBudget.rankFour_threshold_in_NP_explicit` via `CubicSliceRowBits.preRow_cleared` and `raw_cleared` (`Lean/rank-four-degree-refactor/`) |
| **Corollary B.1** — Fixed-orthant $\N^3 \to \N^4$ fourth-coordinate padding | `[L]` | `RankFourPaper.threshold_padding` (`Lean/Lean/RankFourPaper.lean`); ternary hardness over $\N^3$ cites Wei (arXiv:2611.07269, 2026) |
| **Example 1.1** — Unit orbit on $N(x,y,z)=1$ and neighboring-slice escape on $h=1$ | `[L]` | `RankFourPaper.Example.norm_step`, `orbit_spec`, `slice_one` (`Lean/Lean/RankFourPaper.lean`); also checked by `scripts/verify_rank_four_examples.py` |
| **Lemma 2.2 & Proposition 4.3** — Cost-preserving minimum transfer and signed-shear descent | `[L]` | `CubicCoupledFacetWidth.minimum_transfer`, `CubicCoupledFacetWidth.above_cost` (`Lean/Lean/CubicCoupledFacetWidth.lean`), plus cost-preserving primitives `CubicOrdinarySlabHeight.representative`, `CubicInteriorShortSlice.slice`, `CubicScalarSlabHeight.descent`, `CubicRadicalSlab.slice`, and `CubicScalarFacetBarrier.clipped` |
| **Theorem C(1) & Proposition 6.1** — Short optimal $\le 3$-generator cell of $O((L+1)^3)$ bits and sublevel domination | `[W]` | Complete written proof in Section 6.1 using `[L]` cost-preserving descent primitives and explicit short bound $U = g(0)$ (independent of the unknown optimum); not yet composed as one top-level Lean theorem |
| **Theorem C(2), Corollary C.1, Theorem C.2** — $\FP^{\NP}$ compact optimizer, exact-attainment verification, single-exponential expansion, two-generator sharpness, $\FP^{\NP}$-completeness, and fixed-rank unboundedness in $\NP$ | `[W]` | Complete written proofs in Sections 6.2–6.3 interfacing with cited external theorems of Ari–Del Pia–Hildebrand (arXiv:2612.15838, 2026) and Ari–Hildebrand (arXiv:2609.18266, 2026) |
| **Theorem D (components)** — Fixed-capacity denominator clearing, limb-mass bounds, scalar Boolean compiler, compact parser, and circuit-description codec | `[L]` | 27 audited Lean 4.19 declarations across `CubicClearedRational`, `CubicArithmeticCompiler`, `CubicClearedCompiler`, `CubicUniformParser`, and `CubicCircuitDescription` (standard axioms only; listed below) |
| **Theorem D (full uniform composition)** — Shared-successor ordinal walker, dense-order FSA, raw-to-typed payload bridge, norm rebasing into one raw-string circuit $C_N$, and exact six-stage point envelope $G \le 240(N+X+2)^3$ | `[W]` | Complete written proof in Section 7; exact six-stage gate counts and $G \le 240(N+X+2)^3$ envelope independently verified across 1,000+ shapes by `scripts/verify_rank_four_examples.py` |

## Core 279-module Lean 4.19 audit

The bundled library in `Lean/` (`Lean/AXIOM-AUDIT.txt`) was built and kernel-replayed across all 279 local modules (20,251 constants):

- `Lean/verification/RankThreeCheck.lean`: 29 declarations verified, standard axioms only.
- `Lean/verification/RankFourCheck.lean`: 13 end-to-end declarations verified (`solveFromCoeffs_correct`, `strictlyPositiveFromCoeffs_correct`, `optimizer_correct`, `threshold_correct`, `strictlyPositive_correct`, `threshold_certificates`, `solveRankFour_correct`, `rankFour_threshold_in_NP`, `rankFour_threshold_NP_complete`, `threshold_padding`, `Example.norm_step`, `Example.orbit_spec`, `Example.slice_one`), standard axioms only.
- `Lean/verification/CompactOptimizerCheck.lean`: checks `CubicCoupledFacetWidth.minimum_transfer`, `above_cost`, `above`, and `slice` (already integrated into `Lean/Lean/CubicCoupledFacetWidth.lean`).
- `Lean/verification/Replay.lean`: full Lean kernel replay of all 279 local project modules.

## Explicit-degree refactor patch (`Lean/rank-four-degree-refactor/`)

The patch `Lean/rank-four-degree-refactor/rank-four-degree.patch` applies cleanly to `Lean/` (`patch -p1 < rank-four-degree-refactor/rank-four-degree.patch`) and upgrades the existential polynomial bounds of `CubicRankFourThreshold.rankFour_threshold_in_NP` to explicit degrees:

- `CubicSliceRowBits.RowCleared`, `clearedWidth`, `int_sum_bound`, `preRow_cleared`, `raw_cleared`
- `CubicDegreeBudget.storage_degree` (`Deg 4 storage`)
- `CubicDegreeBudget.work_degree` (`Deg 8 work`)
- `CubicDegreeBudget.rankFour_threshold_in_NP_explicit` ($O((L+1)^4)$ certificate bits, $O((L+1)^8)$ gates; standard axioms only)

## Audited cleared-compiler component declarations (27 declarations)

The 27 Lean 4.19 declarations independently audited with standard axioms (`propext`, `Classical.choice`, `Quot.sound`) supporting the components of Theorem D are:

- `CubicClearedRational`: `fixedTest_linear_capacity`, `fixedPrepare_spec`, `fixedPrepare_bounds`, `fixedEvalTerms_spec`, `fixedEvalTerms_bounds`, `prepareTrace_payload`
- `CubicArithmeticCompiler`: `plus_correct`, `product_correct`, `leq_correct`, `add_correct`, `mul_correct`, `le_correct`, `term_correct`, `formula_correct`, `sequenceFin_correct`, `meet_correct`
- `CubicClearedCompiler`: `prepareFrom_correct`, `numerator_correct`, `evalTerms_correct`, `test_correct`, `circuit_correct`, `circuit_cost`
- `CubicUniformParser`: `inputParser_wellFormed`, `inputParser_accept`, `inputParser_gates`
- `CubicCircuitDescription`: `decode_encode`, `encode_length`

## Honest limitations and open formalization boundaries

1. **Parsed data vs. raw strings in Theorem B:** The Lean verifier in `CubicRankFourBinaryVerifier` operates on parsed bit-list inputs and returns a Boolean verdict paired with an exact bit-operation gate count. The passage to a uniform Turing machine on raw binary strings is given in Section 7 (`[W]`).
2. **Compact-optimizer composition in Theorem C:** While the key cost-preserving descent primitives (including `CubicCoupledFacetWidth.above_cost` and `minimum_transfer`) are formalized in Lean, the full optimal-cell composition with `U = g(0)` and the interface with the external three-dimensional compact representations of Ari, Del Pia, and Hildebrand are written proofs (`[W]`).
3. **Full raw-string uniform compiler in Theorem D:** The ordinal field walker, nine-field dense-order validator, raw-to-typed payload bridge, and final raw-string composition into a single circuit $C_N$ are written proofs (`[W]`), separate from the 27 audited Lean 4.19 component declarations (`[L]`).
4. **Row-sign bookkeeping note:** In `Lean/Lean/CubicCoupledFacetWidth.lean`, the interpolated row derived from the backward difference matches $-q$ on the critical facet $E$ while absorbing a cubic finite-difference term in the normal coordinate; Equation (16) in Section 4.4 of the manuscript writes the global comparison directly in terms of $q$.
5. **Symbolic checks:** `scripts/verify_rank_four_examples.py` verifies exact symbolic expansions, telescoping identities, convex-fiber straddling signs, norm-packet bit counts, and the six-stage gate envelope $G \le 240(N+X+2)^3$ across finite test grids; it supplements rather than replaces universal proofs.
