# Decidability of Rational Cubic Integer Minimization in Arbitrary Rank

A self-contained paper and Lean 4.36.0 formalization proving that minimizing an arbitrary rational polynomial of degree at most three over the integer points of an arbitrary rational polyhedron is uniformly decidable in every ambient dimension and every recession rank, assuming OpenAI's Effective Truncated Vojta Inequality (December 11, 2026, Theorem A) and Complex Schanuel Theorem (`OAI.NumberTheory.Transcendence.schanuel`, December 11, 2026).

Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF)](papers/cubic-minimization-arbitrary-rank/Cubic-Integer-Minimization-in-Arbitrary-Rank.pdf) · [LaTeX source](papers/cubic-minimization-arbitrary-rank/Cubic-Integer-Minimization-in-Arbitrary-Rank.tex) · [Proof audit](papers/cubic-minimization-arbitrary-rank/PROOF-AUDIT.md)

## The results

Given any ambient dimension $n \ge 1$, any rational polyhedron $P = \{x \in \mathbb{R}^n : A x \le b\}$ ($A \in \mathbb{Q}^{m \times n}$, $b \in \mathbb{Q}^m$), and any rational polynomial $f \in \mathbb{Q}[x_1, \dots, x_n]$ of total degree at most $3$:

- **Theorem 1.1 (Uniform Exact Cubic Integer Minimization in Arbitrary Rank).** Assuming OpenAI's Effective Truncated Vojta Inequality (Theorem A) and Complex Schanuel Theorem, a single uniform Turing algorithm halts on $(n, A, b, f)$ and outputs `empty` if $P \cap \mathbb{Z}^n = \emptyset$, `unbounded` if $\inf_{x \in P \cap \mathbb{Z}^n} f(x) = -\infty$, or `minimum(m*, x*)` with $m^* \in \mathbb{Q}$ and $x^* \in P \cap \mathbb{Z}^n$ attaining the exact minimum $f(x^*) = m^* \le f(x)$ for all $x \in P \cap \mathbb{Z}^n$.
- **Theorem 1.2 (Uniform Rational Threshold Decidability).** Under the same hypotheses, a single uniform Turing algorithm decides, for any rational threshold $t \in \mathbb{Q}$, whether there exists $x \in P \cap \mathbb{Z}^n$ with $f(x) \le t$.
- **Theorem 1.3 (Unconditional Attainment and Escape Decidability).** Without any modern Diophantine or transcendence hypothesis, every rational polynomial bounded below on a nonempty subset of $\mathbb{Z}^n$ takes values in a discrete grid $\frac{1}{D}\mathbb{Z}$ and hence attains its exact rational minimum, and boundedness below for a rational cubic on $P \cap \mathbb{Z}^n$ is uniformly decidable via finite real quantifier elimination.

The proof combines five self-contained components: (1) an Effective Multi-Place Subspace Theorem derived from OpenAI's Effective Truncated Vojta Inequality via dyadic and $p$-adic arithmetic scales, conditioned exterior turning velocity on $\ker da$, and strong Noetherian dimension descent, discharging both effective $S$-unit cutoffs (U) and effective affine integer frames (F); (2) algebraic independence of $\mathbb{Q}$-linearly independent real logarithms of positive algebraic numbers (S) derived from OpenAI's Complex Schanuel Theorem, yielding coupled unit-orbit sign-table decidability via a Galois-module derivation-transfer lemma; (3) cubic recession geometry, coordinate-deleting boundary-flag descent, and quadratic grid-positivity giving unconditional escape decidability; (4) Harrison centroid splitting, unequal-scale Hilbert–Mumford degeneration, a dihedral-doubling involution partition into equal-size conjugate triples, and norm-one torus unit normalization giving a finite cylinder cover of every bounded-below sublevel set; and (5) a sound and complete sequence of finite real sieve stages deciding arbitrary rational thresholds by alternating search.

## Formalization status

| Paper result | Status | Lean declarations |
| --- | --- | --- |
| Lemmas 2.1–2.4 — rounding, turning price, 2D unimodular area, clipping, base-$p$ scales, and Hadamard–pigeonhole gap | Lean / Paper | `quotient_distance_lower_bound`, `turning_price_lower_bound`, `unimodular_2d_area_identity`, `clip_product_bound`, `base_scale_with_height`, `pigeonhole_gap_extraction`, `hadamard_gap_extraction` |
| Theorem 2.6 — Relative Gap and Effective Subspace Theorem | Lean / Paper | `vojta_positive_rank_step`, `relative_gap_descent`, `effective_subspace_from_vojta` (over `EffectiveVojtaDescent`) |
| Theorem 2.7 — effective $S$-unit cutoffs (U) | Lean / Paper | `effective_sunit_cutoff_induction` (term-count combinator; $S$-unit instantiation on paper) |
| Theorem 3.1 — Real Logarithm Algebraic Independence (S) from Complex Schanuel | Lean | `complexSchanuel_algebraicIndependent`, `realLogIndependence_from_schanuel` |
| Lemma 3.2 — matrix derivation transfer, Galois-module centered basis $e^0_{hJ} \in P^0$, tensor centering, and averaged evaluation $A_{b_{gJ}}(A_{b_0}^{-1}v) = (gv + \iota gv)/2$ | Lean / Paper | `derivation_transfer_inverse`, `cosetCenteredBasis_eq_sub_avg`, `cosetCenteredBasis_sum_zero`, `cosetCenteredBasis_eval`, `galois_tensor_sum_centered`, `galois_centered_derivation_eval` |
| Theorem 3.3 and Section 4.2 — sign-recursion termination and 1D real/rational sign-change root witness via IVT | Lean / Paper | `sign_query_recursion_terminates`, `poly_sign_change_has_root`, `ratPoly_sign_change_has_real_root` |
| Lemma 4.1, Propositions 4.2–4.3, and Theorems 4.4 and 4.6 — ray expansion, recession/return inequalities, boundary-flag shift/invariant, concrete `RatCubic` denominator clearing and attainment, and concrete `IntCubic` escape-ray soundness | Lean / Paper | `CubicForm.ray_expansion`, `CubicForm.shift_of_self_orth`, `CubicForm.recession_inequalities`, `CubicForm.flag_step_invariant`, `rational_grid_attains_min`, `ratCubic_int_multiple`, `ratCubic_attains_min`, `IntCubic.ray_expansion`, `intCubic_escape_certificate_sound` |
| Theorems 5.1 and 5.3 — lower-boundedness $\implies H_d \succeq 0$ and $B(d, d, v) = 0$, dihedral-doubling support invariance, and equal-size three-support partition | Lean / Paper | `CubicForm.recession_inequalities_nat`, `CubicForm.lower_bounded_hessian_psd`, `dihedral_doubling_support_invariance`, `three_support_equal_card` |
| Theorem 5.2 — conjugate-triple symmetry and norm-one torus invariance | Lean | `ConjugateTripleBlock.algebra_identities`, `norm_one_torus_invariance` |
| Theorems 6.2 and 1.1–1.3 — concrete finite-cover, executable box, modular, and real-sieve refutation soundness, unconditional `Primrec`/`Computable` positive witness semi-decidability for concrete `IntPolyhedron`/`IntCubic`, alternating search, threshold decision from a negative sieve certificate, exact minimum search, and three-way verdict existence | Lean / Paper | `intBoxRefutesCheck_sound`, `intCubic_finite_cover_sound`, `intCubic_real_sieve_sound`, `intCubic_eval_primrec`, `intPolyhedron_mem_primrec`, `intCubic_witness_semidecidable`, `computable_alternating_search`, `intCubic_threshold_decider_from_sieve_cert`, `computable_exact_min_search`, `ratCubic_three_way_verdict_exists` |

The formalization is built in Lean 4.36.0 with Mathlib v4.36.0. The [axiom audit](Lean/AXIOM-AUDIT.txt) covers 47 declarations, which depend only on `propext`, `Classical.choice`, and `Quot.sound`, with OpenAI's Effective Truncated Vojta Inequality and Complex Schanuel Theorem passed as explicit typed parameters (no custom axioms). Notably, `galois_centered_derivation_eval` proves the Lemma 3.2(ii) centered projection and averaged evaluation identity in $N \otimes_K K[G/J]$, `CubicForm.lower_bounded_hessian_psd` proves transverse Hessian positive semidefiniteness $H_d \succeq 0$ from discrete lower-boundedness, `intCubic_escape_certificate_sound` and `intCubic_finite_cover_sound` / `intCubic_real_sieve_sound` prove concrete escape-ray and finite-cover/sieve refutation soundness for `IntPolyhedron`/`IntCubic`, `poly_sign_change_has_root` and `ratPoly_sign_change_has_real_root` prove 1D polynomial sign-change root existence via the intermediate value theorem, and `intCubic_witness_semidecidable` proves positive threshold semi-decidability unconditionally for concrete integer polyhedra and cubics. The algebraic-geometric Vojta model and number-field Bombieri–Vaaler descent (Section 2.2), Kronecker density (Lemma 3.2(ii)), retraction-basis dimension bound and indecomposability classification (Theorem 5.1), unequal-scale degeneration and finite cylinder cover (Theorem 5.3), ultrapower completeness of the negative real-sieve/QE certificates (Theorems 4.6 and 6.2), and full Sturm–Tarski quantifier elimination are proved in full in the manuscript text. See [PROOF-AUDIT.md](papers/cubic-minimization-arbitrary-rank/PROOF-AUDIT.md) for the exact claim-by-claim fidelity breakdown.

## Reproduce

Install [elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
bash scripts/verify.sh
```

This checks `SHA256SUMS`, fetches the Mathlib cache, builds the Lean library, runs `Audit.lean`, and compares the axiom output against `Lean/AXIOM-AUDIT.txt`. Set `VERIFY_LOG_DIR` to choose the log directory, or pass `--checks-only` to check the manifest without running Lean.

For the Lean build alone:

```sh
cd Lean
lake exe cache get
lake build
lake env lean Audit.lean
```

To build the manuscript:

```sh
cd papers/cubic-minimization-arbitrary-rank
pdflatex -interaction=nonstopmode -halt-on-error Cubic-Integer-Minimization-in-Arbitrary-Rank.tex
pdflatex -interaction=nonstopmode -halt-on-error Cubic-Integer-Minimization-in-Arbitrary-Rank.tex
pdflatex -interaction=nonstopmode -halt-on-error Cubic-Integer-Minimization-in-Arbitrary-Rank.tex
```

## Recession rank three, four, and five

This repository also holds the three earlier papers of the series, which treat the same problem when the recession rank is at most three, four, and five. Each is kept as it was written, under its own date.

- **Rank three (December 1, 2026).** Jason Gray, *Computing Cubic Integer Minima on Polyhedra of Recession Rank at Most Three*. [PDF](rank-at-most-four/papers/rank-three/Cubic-Integer-Minimization-Through-Recession-Rank-Three.pdf) · [LaTeX source](rank-at-most-four/papers/rank-three/Cubic-Integer-Minimization-Through-Recession-Rank-Three.tex)
- **Rank four (December 3, 2026).** Jason Gray, *Decidability and NP-Completeness for Cubic Integer Minimization in Recession Rank Four*. [PDF](rank-at-most-four/papers/rank-four/Decidability-and-NP-Completeness-for-Cubic-Integer-Minimization-in-Recession-Rank-Four.pdf) · [LaTeX source](rank-at-most-four/papers/rank-four/Decidability-and-NP-Completeness-for-Cubic-Integer-Minimization-in-Recession-Rank-Four.tex)
- **Rank five (December 3, 2026).** Jason Gray, *Deciding Cubic Integer Minimization in Recession Rank Five*. [PDF](rank-five/Deciding-Cubic-Integer-Minimization-in-Recession-Rank-Five.pdf) · [LaTeX source](rank-five/Deciding-Cubic-Integer-Minimization-in-Recession-Rank-Five.tex) · [Arithmetic budgets](rank-five/Rank-Five-Arithmetic-Budgets.md) · [Baker core exponent](rank-five/Baker-Core-Exponent.md)

The Lean 4.19.0 project for recession rank at most four is in [`rank-at-most-four/`](rank-at-most-four/), with its own README and `verify.sh`. The main workflow builds the arbitrary-rank formalization in `Lean/`.

## Cubic arithmetic beyond minimization

The companion monograph is in [`beyond-minimization/`](beyond-minimization/), with its own README.

- **December 18, 2026.** Jason Gray, *Cubic Arithmetic Beyond Minimization: Norm Jets, Expressive Barriers, Complexity Towers, and Ternary Obstructions*. [PDF](beyond-minimization/papers/cubic-arithmetic-beyond-minimization/Cubic-Arithmetic-Beyond-Minimization.pdf) · [LaTeX source](beyond-minimization/papers/cubic-arithmetic-beyond-minimization/Cubic-Arithmetic-Beyond-Minimization.tex) · [Proof audit](beyond-minimization/papers/cubic-arithmetic-beyond-minimization/PROOF-AUDIT.md)

It treats why degree three is the exact algebraic and expressive threshold, the exponential-tower optimizer heights and the NEXP-, NP- and PSPACE-hardness that cubic integer problems generate, and where the exact boundary of single signed cubic equations stands. Its Lean 4.36.0 package is in [`beyond-minimization/Lean/`](beyond-minimization/Lean/), built by the second workflow; to check it by hand, run `bash beyond-minimization/scripts/verify.sh`.

## License

The Lean formalization and code are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.
