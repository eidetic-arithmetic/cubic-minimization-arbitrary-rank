# Decidability of Rational Cubic Integer Minimization in Arbitrary Rank

## Updated and additional manuscript reading copies — 2 January 2027 UTC

- [Decidability of rational cubic integer minimization in arbitrary rank](research-drafts/staged-reading-copies-2027-01-02/cubic-minimization-arbitrary-rank/papers/cubic-minimization-arbitrary-rank/Decidability-of-Rational-Cubic-Integer-Minimization-in-Arbitrary-Rank.pdf) — [source](research-drafts/staged-reading-copies-2027-01-02/cubic-minimization-arbitrary-rank/papers/cubic-minimization-arbitrary-rank/Decidability-of-Rational-Cubic-Integer-Minimization-in-Arbitrary-Rank.tex), [proof audit](research-drafts/staged-reading-copies-2027-01-02/cubic-minimization-arbitrary-rank/papers/cubic-minimization-arbitrary-rank/PROOF-AUDIT.md). The arbitrary-rank result retains the named effective truncated Vojta and complex Schanuel inputs. Theorem 5.3 is a written induction; the Lean witness export has explicit bounded-instance, listing, supply and lattice-frame hypotheses.
- [Cubic arithmetic beyond minimization](research-drafts/staged-reading-copies-2027-01-02/cubic-arithmetic-beyond-minimization/papers/cubic-arithmetic-beyond-minimization/Cubic-Arithmetic-Beyond-Minimization.pdf) — [source](research-drafts/staged-reading-copies-2027-01-02/cubic-arithmetic-beyond-minimization/papers/cubic-arithmetic-beyond-minimization/Cubic-Arithmetic-Beyond-Minimization.tex), [proof audit](research-drafts/staged-reading-copies-2027-01-02/cubic-arithmetic-beyond-minimization/papers/cubic-arithmetic-beyond-minimization/PROOF-AUDIT.md). External assumptions and written versus formalized claims are separated in the proof audit.
- [Algebraic, analytic and operational structures of cubic forms](research-drafts/staged-reading-copies-2027-01-02/associated-theory-of-cubics/papers/associated-theory-of-cubics/Associated-Theory-of-Cubics.pdf) — [source](research-drafts/staged-reading-copies-2027-01-02/associated-theory-of-cubics/papers/associated-theory-of-cubics/Associated-Theory-of-Cubics.tex), [proof audit](research-drafts/staged-reading-copies-2027-01-02/associated-theory-of-cubics/PROOF-AUDIT.md). The standalone monograph distinguishes written proofs, Lean core results and exact computational checks.
- [Cubic integer minimization through recession rank three](research-drafts/staged-reading-copies-2027-01-02/cubic-minimization-rank-three/papers/cubic-minimization-rank-three/Cubic-Integer-Minimization-Through-Recession-Rank-Three.pdf) — [source](research-drafts/staged-reading-copies-2027-01-02/cubic-minimization-rank-three/papers/cubic-minimization-rank-three/Cubic-Integer-Minimization-Through-Recession-Rank-Three.tex), [proof audit](research-drafts/staged-reading-copies-2027-01-02/cubic-minimization-rank-three/PROOF-AUDIT.md). The audited unconditional rank-three optimizer is distinct from arbitrary-rank conditional claims.
- [Cubic integer minimization in recession rank four](research-drafts/staged-reading-copies-2027-01-02/cubic-minimization-rank-four/papers/cubic-minimization-rank-four/Cubic-Integer-Minimization-in-Recession-Rank-Four.pdf) — [source](research-drafts/staged-reading-copies-2027-01-02/cubic-minimization-rank-four/papers/cubic-minimization-rank-four/Cubic-Integer-Minimization-in-Recession-Rank-Four.tex), [proof audit](research-drafts/staged-reading-copies-2027-01-02/cubic-minimization-rank-four/PROOF-AUDIT.md). Rank-four exact optimization and threshold complexity have their own proof and certificate scope.
- [Cubic integer minimization in recession rank five](research-drafts/staged-reading-copies-2027-01-02/cubic-minimization-rank-five/papers/cubic-minimization-rank-five/Cubic-Integer-Minimization-in-Recession-Rank-Five.pdf) — [source](research-drafts/staged-reading-copies-2027-01-02/cubic-minimization-rank-five/papers/cubic-minimization-rank-five/Cubic-Integer-Minimization-in-Recession-Rank-Five.tex), [proof audit](research-drafts/staged-reading-copies-2027-01-02/cubic-minimization-rank-five/PROOF-AUDIT.md). The staged audit records a Lean 4.19 rank-five halting/correctness theorem; running-time bounds are not formalized.
- [One square or two? Sharp decidability boundaries for cubic optimization](research-drafts/staged-reading-copies-2027-01-02/one-versus-two-squares/papers/one-versus-two-squares/One-versus-Two-Squares.pdf) — [source](research-drafts/staged-reading-copies-2027-01-02/one-versus-two-squares/papers/one-versus-two-squares/One-versus-Two-Squares.tex), [proof audit](research-drafts/staged-reading-copies-2027-01-02/one-versus-two-squares/PROOF-AUDIT.md). Updated 57-page monograph on fixed convex quadratic domains with arbitrary additional free coordinates; its classification does not settle a single unrestricted signed cubic equation. Audit reports 261 Lean modules.

The PDFs, TeX and proof-scope documents are exact staged reading copies from Math commit `3734e4182357d9d09c98014022dae4b89d7f648d`. Prior public editions and their accompanying formalization packages remain untouched; where a newer staged edition is linked here it should be used for current mathematical scope. These copies are not a new Lean replay or peer-review claim.



**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

[Current research-draft credit edition](CREDIT-EDITION-2026-12-27.tsv); original public source snapshot [`c7c276754de5`](https://github.com/eidetic-arithmetic/cubic-minimization-arbitrary-rank/tree/c7c276754de550fc090588382db2683c27eee942) remains accessible. Earlier published papers and existing acknowledgments unchanged.

A self-contained paper and Lean 4.36.0 formalization proving that minimizing an arbitrary rational polynomial of degree at most three over the integer points of an arbitrary rational polyhedron is uniformly decidable in every ambient dimension and every recession rank, assuming OpenAI's Effective Truncated Vojta Inequality (December 11, 2026, Theorem A) and Complex Schanuel Theorem (`OAI.NumberTheory.Transcendence.schanuel`, December 11, 2026).

Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF)](papers/cubic-minimization-arbitrary-rank/Decidability-of-Rational-Cubic-Integer-Minimization-in-Arbitrary-Rank.pdf) · [LaTeX source](papers/cubic-minimization-arbitrary-rank/Decidability-of-Rational-Cubic-Integer-Minimization-in-Arbitrary-Rank.tex) · [Proof audit](papers/cubic-minimization-arbitrary-rank/PROOF-AUDIT.md)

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
| Lemma 2.5 and Theorem 2.6 — Conditioned-velocity `logCan_lower` derivation, Relative Gap, and Effective Subspace Theorem | Lean / Paper | `lemma25_logCan_lower`, `vojta_positive_rank_step`, `relative_gap_descent`, `relative_gap_from_velocity`, `effective_subspace_from_vojta`, `effective_subspace_from_velocity` |
| Theorem 2.7 — effective $S$-unit cutoffs (U) | Lean / Paper | `effective_sunit_cutoff_induction` (term-count combinator; $S$-unit instantiation on paper) |
| Theorem 3.1 — Real Logarithm Algebraic Independence (S) from Complex Schanuel | Lean | `complexSchanuel_algebraicIndependent`, `realLogIndependence_from_schanuel` |
| Lemma 3.2 — matrix derivation transfer, Galois-module centered basis $e^0_{hJ} \in P^0$, tensor centering, and averaged evaluation $A_{b_{gJ}}(A_{b_0}^{-1}v) = (gv + \iota gv)/2$ | Lean / Paper | `derivation_transfer_inverse`, `cosetCenteredBasis_eq_sub_avg`, `cosetCenteredBasis_sum_zero`, `cosetCenteredBasis_eval`, `galois_tensor_sum_centered`, `galois_centered_derivation_eval` |
| Theorem 3.3 and Section 4.2 — sign-recursion termination and 1D real/rational sign-change root witness via IVT | Lean / Paper | `sign_query_recursion_terminates`, `poly_sign_change_has_root`, `ratPoly_sign_change_has_real_root` |
| Lemma 4.1, Propositions 4.2–4.3, and Theorems 4.4 and 4.6 — ray expansion, recession/return inequalities, boundary-flag shift/invariant, concrete `RatCubic` denominator clearing and attainment, and concrete `IntCubic` escape-ray soundness | Lean / Paper | `CubicForm.ray_expansion`, `CubicForm.shift_of_self_orth`, `CubicForm.recession_inequalities`, `CubicForm.flag_step_invariant`, `rational_grid_attains_min`, `ratCubic_int_multiple`, `ratCubic_attains_min`, `IntCubic.ray_expansion`, `intCubic_escape_certificate_sound` |
| Theorems 5.1 and 5.3 — lower-boundedness $\implies H_d \succeq 0$ and $B(d, d, v) = 0$, dihedral-doubling support invariance, equal-size three-support partition, and determinant weight-sum equality $3\dim W_b = \dim V_b$ | Lean / Paper | `CubicForm.recession_inequalities_nat`, `CubicForm.lower_bounded_hessian_psd`, `dihedral_doubling_support_invariance`, `three_support_equal_card`, `weight_sum_conjugate_triple_equality` |
| Theorem 5.2 — conjugate-triple symmetry and norm-one torus invariance | Lean | `ConjugateTripleBlock.algebra_identities`, `norm_one_torus_invariance` |
| Lemma 6.1, Theorems 6.2 and 1.1–1.3 (Stages 6–7) — eigenvalue doubling, min-norm minimizer, finite ring closure, Lemma 6.1 strict-sign lifting, concrete `RealSieveSurvives` soundness and bounded-rescale completeness, unconditional `Primrec`/`Computable` positive witness semi-decidability, total `Computable` threshold decision from the paper's real sieve, exact minimum search, and three-way verdict existence | Lean / Paper | `no_nonzero_eigenvalue_of_doubling`, `intCubic_min_norm_minimizer_exists`, `int_ring_closure_no_unit_interval`, `sieve_lift_strict_sign`, `realSieve_sound`, `realSieve_complete_from_bounded_rescale`, `intCubic_threshold_decider_from_real_sieve`, `intBoxRefutesCheck_sound`, `intCubic_finite_cover_sound`, `intCubic_real_sieve_sound`, `intCubic_eval_primrec`, `intPolyhedron_mem_primrec`, `intCubic_witness_semidecidable`, `computable_alternating_search`, `intCubic_threshold_decider_from_sieve_cert`, `computable_exact_min_search`, `ratCubic_three_way_verdict_exists` |
| Theorems 1.1–1.3 and 6.2 (Stage 8, End-to-End 424-module proof) — Sturm–Tarski real QE, boundary flags, unequal-scale degeneration, conjugate-triple partition, simultaneous boundedness, full finite real sieve soundness & completeness, unconditional escape decidability, and uniform `Computable` exact minimization and threshold decidability taking only `ComplexSchanuel` and `EffectiveSubspace.Statement` | Lean | `complexSchanuel_to_cubicMin`, `uniform_cubic_minimization_arbitrary_rank`, `uniform_cubic_threshold_arbitrary_rank`, `unconditional_cubic_escape_decidable`, `finite_real_sieve_sound_and_complete`, `CubicMin.ComplexSchanuel.minimize`, `CubicMin.ComplexSchanuel.below`, `CubicMin.Machine.escape_spec`, `CubicMin.Input.sieve` |

The formalization is built in Lean 4.36.0 with Mathlib v4.36.0 (`Lean/CubicMinimizationAllRank.lean`, the 424-module `Lean/ArbitraryRank/` development, and `Lean/CubicPaper15Bridge.lean`). The [axiom audit](Lean/AXIOM-AUDIT.txt) covers 67 declarations, all passing transitive `leanchecker` kernel replay and depending only on `propext`, `Classical.choice`, and `Quot.sound`, with OpenAI's Effective Truncated Vojta Inequality / Effective Subspace Theorem and Complex Schanuel Theorem passed as explicit typed parameters (no custom axioms, zero `sorry`, zero `native_decide`). Notably, `Lean/ArbitraryRank/` + `Lean/CubicPaper15Bridge.lean` discharge all previously assumed sieve-completeness, QE-oracle, and bounded-rescaling steps end to end (`uniform_cubic_minimization_arbitrary_rank`, `uniform_cubic_threshold_arbitrary_rank`, `unconditional_cubic_escape_decidable`, `finite_real_sieve_sound_and_complete`), while `Lean/CubicMinimizationAllRank.lean` verifies Stages 1–7 including `lemma25_logCan_lower`, `EffectiveVojtaFromVelocity`, `weight_sum_conjugate_triple_equality`, `sieve_lift_strict_sign`, and `realSieve_sound`. In addition, `scripts/worked_example.py` reproducibly verifies the Section 6.1 worked numerical example ($\mathbb{Q}(\alpha)$, $\alpha^3 - 4\alpha^2 - 1 = 0$). See [PROOF-AUDIT.md](papers/cubic-minimization-arbitrary-rank/PROOF-AUDIT.md) for the exact claim-by-claim fidelity breakdown.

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
pdflatex -interaction=nonstopmode -halt-on-error Decidability-of-Rational-Cubic-Integer-Minimization-in-Arbitrary-Rank.tex
pdflatex -interaction=nonstopmode -halt-on-error Decidability-of-Rational-Cubic-Integer-Minimization-in-Arbitrary-Rank.tex
pdflatex -interaction=nonstopmode -halt-on-error Decidability-of-Rational-Cubic-Integer-Minimization-in-Arbitrary-Rank.tex
```

## Recession rank three, four, and five

This repository also holds the three earlier papers of the series, which treat the same problem when the recession rank is at most three, four, and five. Each is kept as it was written, under its own date.

- **Rank three (December 1, 2026).** Jason Gray, *Computing Cubic Integer Minima on Polyhedra of Recession Rank at Most Three*. [PDF](rank-at-most-four/papers/rank-three/Cubic-Integer-Minimization-Through-Recession-Rank-Three.pdf) · [LaTeX source](rank-at-most-four/papers/rank-three/Cubic-Integer-Minimization-Through-Recession-Rank-Three.tex)
- **Rank four (December 3, 2026).** Jason Gray, *Decidability and NP-Completeness for Cubic Integer Minimization in Recession Rank Four*. [PDF](rank-at-most-four/papers/rank-four/Decidability-and-NP-Completeness-for-Cubic-Integer-Minimization-in-Recession-Rank-Four.pdf) · [LaTeX source](rank-at-most-four/papers/rank-four/Decidability-and-NP-Completeness-for-Cubic-Integer-Minimization-in-Recession-Rank-Four.tex)
- **Rank five (December 3, 2026).** Jason Gray, *Deciding Cubic Integer Minimization in Recession Rank Five*. [PDF](rank-five/Deciding-Cubic-Integer-Minimization-in-Recession-Rank-Five.pdf) · [LaTeX source](rank-five/Deciding-Cubic-Integer-Minimization-in-Recession-Rank-Five.tex) · [Arithmetic budgets](rank-five/Rank-Five-Arithmetic-Budgets.md) · [Baker core exponent](rank-five/Baker-Core-Exponent.md)

The Lean 4.19.0 project for recession rank at most four is in [`rank-at-most-four/`](rank-at-most-four/), with its own README and `verify.sh`. The main workflow builds the arbitrary-rank formalization in `Lean/`.

The independent [rank-five Lean 4.19.0 source package](rank-five/README.md) includes the pinned 706-module workspace and audit driver for the **unconditional** rank-five optimizer. It does not use the arbitrary-rank project's Vojta or Schanuel inputs.

## Cubic arithmetic beyond minimization

The companion monograph is in [`beyond-minimization/`](beyond-minimization/), with its own README.

- **December 18, 2026.** Jason Gray, *Cubic Arithmetic Beyond Minimization: Norm Jets, Expressive Barriers, Complexity Towers, and Ternary Obstructions*. [PDF](beyond-minimization/papers/cubic-arithmetic-beyond-minimization/Cubic-Arithmetic-Beyond-Minimization.pdf) · [LaTeX source](beyond-minimization/papers/cubic-arithmetic-beyond-minimization/Cubic-Arithmetic-Beyond-Minimization.tex) · [Proof audit](beyond-minimization/papers/cubic-arithmetic-beyond-minimization/PROOF-AUDIT.md)

It treats why degree three is the exact algebraic and expressive threshold, the exponential-tower optimizer heights and the NEXP-, NP- and PSPACE-hardness that cubic integer problems generate, and where the exact boundary of single signed cubic equations stands. Its Lean 4.36.0 package is in [`beyond-minimization/Lean/`](beyond-minimization/Lean/), built by the second workflow; to check it by hand, run `bash beyond-minimization/scripts/verify.sh`.

## Working drafts

[Paper 9: Boundary flags, conjugate splittings and coupled units, and the drift companion](work-in-progress/paper-9/README.md). Separate draft versions; the released paper and Lean package above are unchanged.

## License

The Lean formalization and code are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.

## Additional research draft: nonlinear cubic readouts

[Reader guide and stronger Section 20 proof](work-in-progress/paper-9/README.md#stronger-qualitative-obstruction-finite-nonlinear-bands). The archival Paper 9 proves a finite accepted set in fixed-width nonlinear polynomial bands, and a rational-line restriction for curve components, beyond the earlier polylogarithmic estimate. This is the written research draft, not a new formalization.

## Related research draft — December 2026

[How Infinity Makes the Rank-Three Cubic Search Finite](research-drafts/infinity-and-finite-search/README.md): original working manuscript and exact example-check artifacts, preserved separately for review. See the draft guide for scope, arithmetic assumptions, and verification boundaries.

## Additional dated cubic frontiers — research drafts

Public archival drafts added 25 December 2026; the dated manuscripts and formal source snapshots are unchanged. These supplements do not modify the released Paper 15 argument or its Lean library.

- [Rank-six stationary returns](research-drafts/rank-six-stationary-returns/README.md): December 5 written unconditional decision for the recognized sextic field-norm-trace class with arbitrary lower terms and shared walls under the stated hypotheses. The unrestricted rank-six problem remains open.
- [Integer-grid shifted-tube implication](research-drafts/integer-grid-shifted-tubes/README.md): December 17 theorem and December 21 conditional Lean reduction from finite transverse rational-row cover. The missing effective number-field construction is separate; no unrestricted-real premise or full formal repair is claimed.
- [Rank and zero-flat complexity](research-drafts/rank-complexity/README.md): December 13 written transition theorems for small arithmetic gap, bounded arithmetic constructions, and conditional quantitative frame/TOWER upper bound. The unrestricted classification remains open.

## December 26, 2026 — dated research-draft continuation

- [Computable transverse integer-row cover](research-drafts/computable-transverse-row-cover/README.md) — original dated source, exact proof notes, finite verification and scope limits.

## December 26, 2026 — further dated research drafts

- [Rank-six height inputs and triangular shifts](research-drafts/rank-six-height-and-triangular-shifts/README.md) — exact original proof drafts, research dates and computational scope.
- [Sharp complexity of integer cubic threshold and value](research-drafts/sharp-complexity/README.md) — exact original proof drafts, research dates and computational scope.

## December 26, 2026 UTC — latest cubic counting and complexity drafts

- [Variable-grid return scales, last visits and typical heights](research-drafts/rank-six-height-and-triangular-shifts/README.md)
- [Polynomial-space signed windows and stationarity layers](research-drafts/sharp-complexity/README.md)
- [Single and simultaneous witness peak laws](research-drafts/infinity-and-finite-search/README.md)

All exact source proofs, dated provenance and freshly replayed finite checks. See each guide for hypotheses and remaining limitations.

## December 26, 2026 UTC — later prime-height and arithmetic-complexity proofs

- [Prime tails, oscillation and fixed-grid edge restrictions](research-drafts/rank-six-height-and-triangular-shifts/README.md#december-26-2026-utc--prime-tails-oscillating-visits-and-fixed-grid-edge-obstructions): prime-denominator visits through exponent 25/6 for the specified shifted triangle using the cited arithmetic/character input, and exact upper bounds on fixed polynomial quotient exponent and specific edge branches. General classical fixed-grid rank six remains open.
- [One congruence and fixed polynomial pivots](research-drafts/sharp-complexity/README.md#december-26-2026-utc--the-one-row-obstruction-and-short-fixed-pivots): reduction to cubic unboundedness and exact short-remainder criterion, not a general PSPACE upper bound. Q1 conditional threshold/value scope remains distinct from expanded optimizer output length.

## December 26, 2026 UTC — fixed triangular height and sharp observed-prime approximation

- [Finite height and joint-count continuation](research-drafts/rank-six-height-and-triangular-shifts/README.md#december-26-2026-utc--finite-and-all-height-stopping-interval-costs-and-observed-prime-gaps) gives a source-reported 28-point classification through height 10^1,000,000, classical stopping on stated determinant loci, and all-height stopping for the fixed triangle via cited nonclassical arithmetic input (no numerical comparison with the finite interval). It also gives sharp interval-certificate costs and varying-prime approximation with coefficient n(n−1)/2 and an osculating-flag inverse result. Recent public research drafts; three fresh finite scripts and small-enumeration check; no complete independent analytic or Lean audit. General classical rank-six decision remains open.

## December 26, 2026 UTC — small determinant restriction

- [Fixed small determinant fibres](research-drafts/rank-six-height-and-triangular-shifts/README.md#december-26-2026-utc--fixed-small-determinant-fibres) — effective equations and derivative vanishing at specified high points, not general classical rank-six stopping. [Related six-block coefficient correction](https://github.com/eidetic-arithmetic/cubic-septic-rank-transition-and-algebraic-rays/blob/3203ac405bec37f672858fa309e662a326c57457/research-drafts/dependent-ray-classical-stopping/six-block-choices-2026-12-26/ERRATUM-2026-12-26.md).

### Rational-line grid endpoints — 27 December 2026 UTC

[Dated research draft](research-drafts/rational-line-grid-endpoints-2026-12-27/README.md): exact endpoint powers equivalent to simultaneous bad approximability for rational lines, primitive grid returns and signature restrictions. No general shifted-tube or arbitrary-rank claim.

## December 27, 2026 UTC — latest research draft continuation

[Fixed mixed determinant: twelve visits](research-drafts/rank-six-height-and-triangular-shifts/README.md) — exact count on the specified determinant fibre, not full rank-six decision.

## December 27, 2026 UTC — curved-domain and homogeneous-guard drafts

[Sharp one-square/two-square boundary and homogeneous quadratic guards](research-drafts/curved-domains-and-homogeneous-guards-2026-12-27/README.md): unconditional one-square optimization and polynomial certificates; c.e.-complete rank-two paraboloid instances; fixed rank-four quadratic guard at homogeneous cubic level one. Includes exact source provenance and fourteen fresh finite checker replays; not a solution of the unrestricted single-cubic or polyhedral rank-six problem.

[Fixed triangle: nonzero minor size and divisibility](research-drafts/rank-six-height-and-triangular-shifts/README.md#27-december-utc--small-nonzero-minors-and-divisibility) — restricted proper algebraic cuts, not an unrestricted last height.

### December 27, 2026 UTC — one free coordinate, arbitrary c.e. images and exact four-variable optimization

[Curved-domain continuation](research-drafts/curved-domains-and-homogeneous-guards-2026-12-27/README.md#27-december-2026-0831-utc--hierarchy-and-fixed-scalar-images): exact four-variable decision, rank-two recession-span hardness on a single standard paraboloid, finite-fibre scalar undecidability and arithmetical hierarchy for varying linear coefficients. These are dated research drafts, not general polyhedral or single-cubic decidability.

[Forced denominator growth at the fixed triangle](research-drafts/rank-six-height-and-triangular-shifts/README.md#27-december-2026-utc--forced-denominator-growth-at-the-fixed-triangle) — new restricted classical effective polynomial bound for a small reduced denominator and small coefficients in a quadratic pencil; general rank-six minimization remains open.

### December 28, 2026 UTC — executable fixed-guard classification

[One square or two? Formal executable optimizer and section-degree checkpoint](research-drafts/curved-domains-and-homogeneous-guards-2026-12-27/FORMAL-EXECUTABLE-2026-12-28.md): 215 exact local Lean modules, source-reported 261-module checked closure; exact algorithmic-side optimization for rational convex guards and integral costs in lattice coordinates. The smallest total hard dimension remains open.
