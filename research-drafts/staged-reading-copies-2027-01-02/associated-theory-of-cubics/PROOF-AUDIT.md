# Proof and Verification Audit

This document maps every headline theorem and numbered section theorem in *Algebraic, Analytic, and Operational Structures of Cubic Forms: Ring Stratifications, Unit Clocks, Consecutive Cubic Norms, and Stabilizer Gates* (`papers/associated-theory-of-cubics/Associated-Theory-of-Cubics.tex`) to its verification status.

## Verification Tags

- **[L]** — Formally verified in Lean 4.36.0 + Mathlib v4.36.0 (`Lean/AssociatedTheoryOfCubics/`), audited via `Lean/Audit.lean` with zero `sorry`, zero custom axioms, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **[W]** — Complete self-contained mathematical proof in `Associated-Theory-of-Cubics.tex` (with external published/preprint citations explicitly identified).
- **[C]** — Independently checked by exact integer/rational arithmetic in `scripts/verify_all.py`.

## Theorem-by-Theorem Audit Ledger

### Part I — Algebraic and Geometric Invariants of Cubic Rings, Rays, and Jets

| Paper Ref. | Result | Status | Lean 4.36.0 Declaration(s) / Computational Check |
| :--- | :--- | :--- | :--- |
| **Theorem A / §2** | **Closed-Form Cotangent & Gluing Stratification of Cubic Rings** | **[L] + [W] + [C]** | |
| Lemma 2.1 | Local structure & Smith-adapted sublattices | [W] | Written proof via $\GL_2(\Z_p)$ and Hensel's lemma. |
| Theorem 2.1 | Closed-form SNF of $\Omega^1_{R_f/\Z}$ (primitive & imprimitive, odd $p$ and $p=2$) | [L] + [W] + [C] | `disc_scale`, `hess_scale`, `hess_disc_syzygy`, `derivative_mul_matrix_det`, `derivative_adjugate_first_col`, `two_adic_block_det`; `verify_all.py` checks 20 primitive & imprimitive forms against exact $6 \times 9$ SNF. |
| Theorem 2.2 | Relative cotangent and gluing laws ($T$, $H_1(\LL_{\cO/R_f})$, $I^2 \le |T| \le I^3$) | [W] | Written proof via Dedekind conductor--different formula and Jacobi--Zariski exact sequence. |
| Theorem 2.3 | Class II monogenicity invisibility (smallest separating pair $D = -23$) | [L] + [W] + [C] | `witnessD23_same_disc_and_monogenic`, `witnessD23_non_monogenic` (complete proof over $\Z$); checked in `verify_all.py`. |
| Theorem 2.4 | Global densities, Gluing--Index Euler product $E_p(x, y)$, and quantization--cotangent fusion | [L] + [W] + [C] | `quantization_minors_eq_hessian`; `verify_all.py` verifies fusion on all 20 forms and $E_p(1, 1) = 1$. |
| Theorem 2.5 | Universal $1$-dimensional blowup product and Complexity--Gluing Equivalence | [W] | Written proof via minimal reductions, Tate--Gulliksen--Avramov, Weierstrass preparation, and Northcott/Macaulay identities. |
| **Theorem B / §3** | **Cubic Unit Clocks, Two Exceptional Discriminants, and 546 Spectrum** | **[L] + [W] + [C]** | |
| Proposition 3.1 | Coefficient classification & cubic derivative matrix cofactor law | [L] + [W] | `deriv_matrix_det_eq_neg_disc`. |
| Theorem 3.2 | Exact Two-Discriminant Cubic Unit Clock Theorem ($\Delta \in \{49, 697\}$) | [L] + [W] + [C] | `shift_one_preserves_disc`, `disc_49_adjacent_clock`, `disc_697_adjacent_clock`; `verify_all.py` certifies all 16 tail polynomials ($|a| \ge 40$) and exhaustively checks all 316 finite clocks ($|a| \le 39$). |
| Theorem 3.3 | Triple-root line law and all-degree eventual periodicity | [W] | Written proof using Bogart--Goodrick--Woods parametric CVP. |
| Theorem 3.4 | Exact cyclic trace-loss spectrum $\gcd(n, 546) = 1$ and independent spacing in $[1, 25/4]$ | [L] + [W] + [C] | `no_ordinary_triple_mod_2`, `no_ordinary_triple_mod_3`, `no_ordinary_triple_mod_7`, `no_ordinary_triple_mod_13`, `ordinary_triple_mod_5`, `ordinary_triple_mod_11`, `obstructed_modulus_eq_546`; `verify_all.py` checks all primes $p \le 43$. |
| Theorem 3.5 | Delian blind fiber at $\rho = 1/18$ and stride-$2$ index-$5$ suborder ambiguity | [L] + [W] + [C] | `delian_four_clocks_disc`; `verify_all.py` checks $\rho = 1/18$ across all 4 clocks and exact stride-$2$ indices for $q \in \{1, 2, 5, 10\}$. |
| **Theorem C / §4** | **Positive Cubic Rays, Node-Product Depth, Third Jets, and Free Cubic Tests** | **[W] + [C]** | |
| Theorem 4.1 | Exact one-real-embedding converse for copositive $d$-variable cubic rays | [W] | Written proof via embedding frame, Bertini theorem, and rational simplex mapping. |
| Proposition 4.2 | Explicit local quintic certificate at $2^{1/5}$ and $1536/\sqrt{5}\cdot\sqrt{q}$ cutoff | [W] + [C] | `verify_all.py` verifies exact floor inequalities for $t$ and exact vanishing of all 25 rational gradient coefficients mod $\alpha^5 - 2$. |
| Theorem 4.3 | B\'ezoutian node-product depth ($V^{D-1} = K$ locally, $V^{\lfloor D/2\rfloor} = K$ globally nodal) | [W] | Written proof via divided-difference Hessian determinant and Dimca--Sticlaru interpolation. |
| Theorem 4.4 | Pointed and unpointed third-jet reconstruction of multi-axis Euler polynomials | [W] | Written proof via compactness criterion $W^\perp = \{x : L_x \text{ compact}\}$. |
| Theorem 4.5 | Linear rank of free cubic tests at strict alternating-form records below $3n/8$ | [W] | Written proof via word-expansion growth bounds and polynomial rank sampling. |
| **Theorem D / §5** | **Variational, Descent, and Exchange Necessity, and Anonymous Class Groups** | **[L] + [W] + [C]** | |
| Theorem 5.1 | Polynomial descent rigidity & exact coset acceleration covering cost | [W] | Written proof via Skolem--Mahler--Lech Zariski density and Laurent's torus theorem. |
| Theorem 5.2 | Three supporting planes of the Delian variational norm action | [L] + [W] + [C] | `unitShift_inv_left`, `unitShift_inv_right`, `delianNorm_unitShift`, `delianNorm_mod_six`, `weightW_unitShift`, `supporting_plane_identities`, `eight_minimal_reduced_atoms`; `verify_all.py` exhaustively checks $[0, 6]^3$. |
| Theorem 5.3 | Shrinking-tube exclusion and exact winner-exchange label price $\lceil\theta^{-q}\rceil$ | [W] | Written proof via irrational-circle density and rank-compression coding. |
| Theorem 5.4 | Anonymous split-prime cubic class group classification and one-pair-bit repair | [W] | Written proof via block-intersection rigidity and mod-$3$ selection parity. |

### Part II — Analytic Cubic Norms, Consecutive Shifts, and Cubic Exponential Phases

| Paper Ref. | Result | Status | Lean 4.36.0 Declaration(s) / Computational Check |
| :--- | :--- | :--- | :--- |
| **Theorem E / §6** | **Simultaneous Local Solubility on Integral Cubic Fibres** | **[L] + [W] + [C]** | |
| Theorem 6.1 | Consecutive three-fibre cube trick ($t = 1 + 2u^3$, $\gg_m X^{1/3}$) | [L] + [W] + [C] | `cube_trick_factorization`; `verify_all.py` verifies exact local acceptance across $|u| \le 40$. |
| Theorem 6.2 | Two fibres by cubic units ($\gg (\log X)^{r_K}$ and $\gg X^{1/3}$ at midpoint) | [L] + [W] | `cubic_unit_norm_trace_identity`. |
| Theorem 6.3 | Exact inert-prime test, sieve exponent $\kappa$, $\le 6$ exceptions $> X^{1/10}$, $2C + S_1 \ge 0.23385 H$ | [W] | Written proof via Selberg $\Lambda^2$ sieve, Richert weights, and alternating dimension-$2/3$ sieve. |
| **Theorem F / §7** | **Three Consecutive Cubic Norms: Milestones, Thresholds, and Obstructions** | **[W]** | |
| Theorem 7.1 | Cubic surface $6(x^3 - 2y^3) = u(w - u)(w + u)$ line orbits $3, 3, 3, 18$ & Picard rank~$1$ | [W] | Written proof via explicit 27-line Galois action. |
| Theorem 7.2 | Single-exception milestones at $X^{0.319}$, $X^{2/5}$, and $X^{5/14}$ | [W] | Written proof via bilinear distribution and alternating upper/lower sieves. |
| Theorem 7.3 | Sharp companion order $N_D \asymp_\delta Y/(\log Y)^{5/3}$ and $1/\log 3$ clustering threshold | [W] | Written proof via specified-divisor pivot bounds and Poisson crossing Borel--Cantelli criterion. |
| Theorem 7.4 | Forced Kummer degree $3^N$ and three-bit entropy deficit $I_3(P) > 1.3 \cdot 10^{-7}$ | [W] | Written proof via Weil character sums, upper $\beta$-sieve moments, and Pinsker's inequality. |
| **Theorem G / §8** | **Cubic Exponential Phases, Binary Balance, and Vieta Cancellation** | **[L] + [W] + [C]** | |
| Theorem 8.1 | Complete classification of balanced binary cubics over $\F_p$ (good direction iff $p > 7$) | [L] + [W] + [C] | `binary_cubic_balanced_mod_3`, `binary_cubic_balanced_mod_5`, `binary_cubic_balanced_mod_7`; checked in `verify_all.py`. |
| Theorem 8.2 | Multi-variable elimination depth and dimension-$3$ directionless family $F_h$ | [W] + [C] | Written proof; `verify_all.py` checks $F_1$ balance at $p = 11$. |
| Theorem 8.3 | All-modulus Vieta cancellation $S_m(V) = 0 \iff m \equiv 2 \pmod 4$ | [L] + [W] + [C] | `vieta_mod_two_reduction`, `vieta_balanced_mod_2_r3`; `verify_all.py` checks $S_m(V)$ across $m \in \{2, \dots, 12\}$. |

### Part III — Binary Cubic Stabilizer Rank, Degree-3 Exact Lifting, and Ternary-Cubic Born Gates

| Paper Ref. | Result | Status | Lean 4.36.0 Declaration(s) / Computational Check |
| :--- | :--- | :--- | :--- |
| **Theorem H / §§9–10** | **Binary Cubic Stabilizer Rank & Degree-3 vs. Degree-4 Lifting Dichotomy** | **[L] + [W]** | |
| Theorem 9.1 | Exact stabilizer rank sandwich $\frac{\kappa}{\sqrt{342}}\sqrt{r(P)} \le \log_2\chi(f_P) \le r(P)$ | [W] | Written proof via deterministic triangular elimination and tensor-power lower bound. |
| Theorem 9.2 | Fixed-degree polynomial equivalence $\log_2\chi((-1)^P) \le \lambda(P) \le p_d(1 + \log_2\chi)$ | [W] | Written proof via nonclassical cubic divided-square bound and Chen--Ye partition rank. |
| Theorem 10.1 | Exact attaining-lift test: deterministic polynomial time for $\deg \le 3$, $\mathsf{NP}$-complete at $\deg = 4$ | [L] + [W] | `quartic_strip_equivalence` (exact integer core of Manders--Adleman strip reduction); written proof for cubic face convexity, real algebraic sampling, and Lenstra's IP. |
| **Theorem I / §11** | **Ternary-Cubic Born Gates, $\{3, 4, 6\}$-Output Classification, and Stability** | **[L] + [W] + [C]** | |
| Theorem 11.1 | Reduction of $3$-output gates to $ND\Nm(\alpha) + \Tr(\alpha) = 0$, order recovery, spin prime-support bound | [L] + [W] + [C] | `dual_cubic_discriminant_identity`, `dual_cubic_witness_identities`, `quaternion_spin_isometry`; `verify_all.py` checks exact dual-cubic multiplication tables and gates at $d = 1, 7, 125$. |
| Theorem 11.2 | Exact $\{3, 4, 6\}$-output minimum classification (five is never the minimum) | [W] + [C] | Written proof via rank-$3$ bilinear transport and simultaneous quaternion equidistribution; `verify_all.py` checks the explicit $D = -23$ inert $4$-output gate. |
| Theorem 11.3 | Causal-history uniqueness, unary-exchange rigidity, and sharp $\min(1, \delta\log n)$ stability | [L] + [W] + [C] | `canonical_three_output_gate_isometry`; checked in `verify_all.py`. |

## Explicitly Open Problems (Not Claimed Proved)

1. Full-acceptance lower bound $C \gg_m X/\log X$ for three consecutive Delian cubic norms at fixed spacing (Section 7).
2. Terminating fixed-order decision procedure for $3$-output forcing Born gates when $\gcd(D, 6) = 1$ and $2$ does not split completely (Section 11).
3. Converse implication from alternating-form deficits to low-rank free cubic relations (Section 4) and $\mathsf{DP}$ vs.\ $\Pi_2^p$ gap for universal bounded quartic lifting (Section 10).
