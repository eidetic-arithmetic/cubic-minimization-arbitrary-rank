# Proof audit: Decidability of Rational Cubic Integer Minimization in Arbitrary Rank

Numbers refer to the compiled paper. Lean names are in the namespace `CubicMinimizationAllRank` inside `Lean/CubicMinimizationAllRank.lean`.

- **[L]** Checked in [Lean](../../Lean/) (Lean 4.36.0, Mathlib v4.36.0), with dependencies only on `propext`, `Classical.choice`, and `Quot.sound`.
- **[C]** Cited external result (OpenAI, *Effective Truncated Vojta Inequality*, December 11, 2026, Theorem A; and OpenAI, *Complex Schanuel's Theorem*, `OAI.NumberTheory.Transcendence.schanuel`, December 11, 2026).
- **[W]** Written in the paper only.

## Claims

| Claim | Status | Lean | Notes on fidelity |
| --- | --- | --- | --- |
| Lemma 2.1 (Quotient distance, turning price, exterior product formula) | [L] / [W] | `quotient_distance_lower_bound`, `turning_price_lower_bound`, `unimodular_2d_area_identity` | Normed-space rounding, operator-norm turning price $\|\varphi\| > R/2$, and 2D unimodular area identity are [L]; dual-lattice transference and exterior product formula are [W]. |
| Lemma 2.2 (Clipping preserves product inequality) | [L] | `clip_product_bound` | Full statement for $M \ge (N_0 - 1)U + \tau$. |
| Lemma 2.3 (Base-$p$ scaling and clock height) | [L] | `base_scale_with_height` | Full statement ($1/p < p^e b \le 1$ and $|e|\log p \le \max(M, U)\log X + \log p$). |
| Lemma 2.4 (Telescoping pigeonhole and Hadamard gap) | [L] | `pigeonhole_gap_extraction`, `hadamard_gap_extraction` | Full statements including strict cutoff $\lambda_{k+1} > B$ and $\lambda_{k+1}/\lambda_k \ge X^{\tau/(4n^2)}$. |
| OpenAI Theorem A (Effective truncated Vojta) | [C] | `EffectiveVojtaDescent` | External input passed as an explicit typed hypothesis structure. |
| Lemma 2.5 (Bounded velocity after conditioning) | [W] | | Written proof only; supplies the log-canonical lower bound inside `EffectiveVojtaDescent`. |
| Theorem 2.6 (Relative Gap and Effective Subspace Theorem) | [L] / [W] | `vojta_positive_rank_step`, `relative_gap_descent`, `effective_subspace_from_vojta` | Genuine strong-induction Noetherian descent and Subspace alternative are [L]; geometric model $(Y, D)$ and restriction of scalars to number fields are [W]. |
| Theorem 2.7 (Effective $S$-unit cutoffs (U)) | [L] / [W] | `effective_sunit_cutoff_induction` | Strong-induction term-count combinator `sunitBound` is [L]; $S$-unit instantiation via the product formula is [W]. |
| Theorem 2.8 (Effective affine integer frames (F)) | [W] | | Written proof via finite real product tests $S_N(x)$ and Minkowski transference. |
| OpenAI Complex Schanuel | [C] | `ComplexSchanuel` | External input passed as an explicit typed `Prop` parameter. |
| Theorem 3.1 (Real logarithm algebraic independence (S)) | [L] | `complexSchanuel_algebraicIndependent`, `realLogIndependence_from_schanuel` | Full Mathlib transcendence-basis proof directly from `ComplexSchanuel`. |
| Lemma 3.2 (Derivation-transfer lemma) | [L] / [W] | `derivation_transfer_inverse` | Matrix-vector derivation identity $D(Lq) = 0 \land D(L) = LT \implies D(q) = -Tq$ is [L]; derivation existence and Kronecker density on $H / (H \cap \mathbb{Z}^m)$ are [W]. |
| Theorem 3.3 (Coupled-logarithm sign-table decidability) | [L] / [W] | `sign_query_recursion_terminates` | Well-founded termination on quotient dimension $d \in \mathbb{N}$ is [L]; polyhedral cell partition and Kronecker lift are [W]. |
| Lemma 4.1 & Proposition 4.2 (Ray expansion, shift, recession inequalities) | [L] | `CubicForm.ray_expansion`, `CubicForm.shift_of_self_orth`, `CubicForm.recession_inequalities` | Full statements for general polarized cubics on $\mathbb{R}^n$. |
| Theorem 4.3 (Unconditional exact rational attainment) | [L] | `rational_grid_attains_min` | Full statement on any nonempty bounded-below $S \subseteq \mathbb{Z}^n$. |
| Theorem 4.4 (Boundary flags) | [L] / [W] | `CubicForm.flag_step_invariant` | Exact flag-step balance identity $f(z - r h) + r g_{d+e}(z - r h) = f(z) + r(1 + b) g_d(z)$ is [L]; subsequence/ultrapower coordinate descent is [W]. |
| Lemma 4.5 & Theorem 4.6 (Quadratic grid-positivity and escape decidability) | [L] / [W] | `computable_escape_decider` | Total Mathlib `Computable` alternating certificate search via `Partrec.rfind` is [L]; ultrapower equivalence and Sturm–Tarski quantifier elimination are [W]. |
| Theorem 5.1 (Centered-involution support invariance and three-support partition) | [W] | | Written dihedral-doubling proof. |
| Theorem 5.2 (Conjugate-triple symmetry and norm-one torus invariance) | [L] | `ConjugateTripleBlock.algebra_identities`, `norm_one_torus_invariance` | Full ring-theoretic proofs ($(S - 2P)(S + P) = 0$ and $\lambda_0 \lambda_1 \lambda_2 = 1$). |
| Theorem 5.3 (Finite cylinder cover) | [W] | | Written proof from boundary flags, short frames, Theorem 5.1, and Dirichlet's unit theorem. |
| Lemma 6.1 & Theorem 6.2 (Strict-sign lifting and finite real sieve) | [W] | | Written 6-step ultrapower and unit-orbit lifting proof. |
| Theorems 1.1–1.3 (Uniform exact minimization, threshold decidability, escape) | [L] / [W] | `computable_alternating_search`, `computable_escape_decider`, `computable_sieve_threshold_decider`, `computable_exact_min_search`, `three_way_verdict_exists`, `all_rank_cubic_minimization_from_openai` | Total Mathlib `Computable` search combinators, three-way verdict existence, and master composition are [L]; concrete Gödel coding of polyhedral/sieve predicates and Sturm–Tarski elimination are [W]. |

## Differences in form

- Both OpenAI external results (`EffectiveVojtaDescent` and `ComplexSchanuel`) enter the Lean library as explicit typed parameters, never as Lean `axiom` declarations.
- In `all_rank_cubic_minimization_from_openai`, the computable certificate predicates `certBounded`, `certEscape`, `witnessAt`, and `sieveFails` (with their soundness and completeness equivalences) are passed as explicit hypotheses; the Lean theorem constructs total `Computable` functions via `Partrec.rfind` and composes them with the verified Noetherian-descent, Schanuel-transcendence, and rational-attainment theorems.
