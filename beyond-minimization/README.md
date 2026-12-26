# Cubic Arithmetic Beyond Minimization: Norm Jets, Expressive Barriers, Complexity Towers, and Ternary Obstructions

A three-part monograph and standalone Lean 4.36.0 + Mathlib v4.36.0 formalization of cubic arithmetic beyond rank-stratified integer minimization: why degree three is the exact algebraic and expressive threshold, how cubic integer problems generate exponential-tower optimizer heights and $\mathsf{NEXP}$-, $\mathsf{NP}$-, and $\mathsf{PSPACE}$-hardness, and where the exact boundary of single signed cubic equations stands.

Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF)](papers/cubic-arithmetic-beyond-minimization/Cubic-Arithmetic-Beyond-Minimization.pdf) · [LaTeX source](papers/cubic-arithmetic-beyond-minimization/Cubic-Arithmetic-Beyond-Minimization.tex) · [Proof audit](papers/cubic-arithmetic-beyond-minimization/PROOF-AUDIT.md)

> **Correction notice (23 December 2026):** [Theorem 9.4's domain and formal premise](THEOREM-9-4-NOTICE.md) require repair. The released unrestricted-real premise is false in the positive-margin range. The general integral-grid theorem and its cutoff corollaries are not established by the current interface. Original editions remain available.

> **Scope clarification (26 December 2026):** [Real versus lattice nonnegativity, soundness, rotation coding, sharp counting and Theorem 6.2 formal coverage](SCOPE-NOTICE-2026-12-26.md). The original manuscript and formal sources remain unchanged. The [Paper 9 verification restoration](../work-in-progress/paper-9/VERIFICATION-NOTICE-2026-12-26.md) is separate.

## The results

### Part I: Why Degree Three Comes First (Sections 1–3)

1. **Theorems 1.1–1.2 (Norm Jets and Sharpness).** The third logarithmic Taylor jet of the regular norm of any finite étale $\mathbb{Q}$-algebra (with marked identity) recovers its full multiplication table, whereas in every dimension $n \ge 3$ the second jet fails to distinguish $\mathbb{Q}(\sqrt[3]{2}) \times \mathbb{Q}^{n-3}$ from $\mathbb{Q}(\sqrt[3]{3}) \times \mathbb{Q}^{n-3}$ (and in dimension $2$, the first jet fails to distinguish $\mathbb{Q}(\sqrt{2})$ from $\mathbb{Q}(\sqrt{3})$).
2. **Theorems 1.3–1.6 (Field Synthesis, Face-Section Rigidity, Triple-Product Norm Rank, and Positive Cubic Observations).** An irrational stationary ray of a ternary cubic synthesizes a cubic subfield $K \subset \mathbb{R}$ and singles out $n = 3$ via quadratic dimension saturation; real-nonnegative cubics on rational polyhedra vanish on the affine hulls of their active-face contacts; the triple product $xyz$ requires exactly $2$ cubic-field norm blocks over cyclic cubic fields and $3$ over non-Galois cubic fields; and finite binary laws correspond bijectively to normalized separately additive copositive cubic observations with sharp degree $3$.
3. **Theorems 2.1–2.2 (Nonnegative Decidability, Lattice-Nonnegative Norm Cubics, and Unrestricted No-Squaring).** Real-nonnegative cubics on arbitrary rational polyhedra have unconditionally decidable Presburger integer zero sets in every dimension (while trilinear-free signed cubics already carry prime-support undecidability assuming Büchi's problem); lattice-nonnegative cubics escape Presburger via the Delian Pell gate and complex cubic norm orbits yet remain unconditionally decidable on arbitrary polyhedra; concave witness thresholds require exact degree $2d$ for $z = x^d$; and even allowing arbitrary sign changes and unrestricted witness heights in dimension $d$ (recession rank $r$), any sound single-cubic threshold gate accepts at most $C(\log_2 N + 2)^{\max(0, r - 1)}$ square (or nonlinear polynomial-band) inputs through $N$, barring full tails and forcing infinite errors on every arithmetic progression.
4. **Theorems 2.3–2.4 (Unimodular Bézout–Concavity Law and Beyond-Quartic Obstructions).** By contrast with sublevel barriers, a single signed cubic equality with one hidden integer witness defines every integer quartic graph $z = f(u)$ identically; one step further, packing three quadratics into a Bézout cubic leaks spurious solutions, $F_{11/5}$ exhibits $5$-adic and zero-line obstructions, and real-empty ellipsoids cap definable power graphs at $D \le \lfloor (r + 3)/2 \rfloor$.
5. **Theorems 3.1–3.2 (Three-Stage Period Tower and Character Killing).** Cubic phases on arbitrary finite abelian groups admit a canonical three-stage subgroup tower $\operatorname{Per}(f) \le K_1 \le K \le G$ governing exact Myhill–Nerode state counts and Stage-$3$ exponential-sum killing (separated explicitly on $\mathbb{Z}/4\mathbb{Z}$ by $\sum i^{2x^3+x} = 0$ versus $\sum i^{x^3} = 2$).

### Part II: Complexity, Succinctness, and Exponential-Tower Optimizer Heights (Sections 4–6)

6. **Lemma 4.1 & Theorem 4.1 (Unconditional Exponential-Tower Optimizer Heights).** Using a self-contained elementary two-logarithm separation bound (with no Baker or Matveev input), an explicit rank-$(6m+3)$ cubic minimization family achieves exact minimum $2m+1$ while every attaining integer minimizer has coordinate bit-length at least the $(m+1)$-fold exponential tower $E_{m+1}(\rho j)$.
7. **Theorems 5.1–5.3 ($\mathsf{NEXP}$-Hardness, Single-Norm $\mathsf{NEXP}$-Completeness, $\mathsf{OptEXP}$ Universality, and Ternary Circuit Compilation).** Cubic integer threshold is unconditionally $\mathsf{NEXP}$-hard, sharpened to $\mathsf{NEXP}$-completeness using one fixed cubic norm and $\mathsf{OptEXP}$ / $\mathsf{EXP}^{\mathsf{NP}}$-parity universality; arbitrary Boolean circuits compile in deterministic polynomial time into one single ternary cubic, proving $\mathsf{NP}$-hardness of $I_3$ and $\#\mathsf{P}$-completeness of orbit counting.
8. **Theorems 6.1–6.3 (Conjugate-Space Budget, Cubic Drift, and Elliptic Curves at Rank-Five Minima).** The conjugate-space bound $3\dim W \le \dim V$ and the Cayley $4$-nodal cubic exclude arithmetic gaps $q_F \in \{1, 3\}$; cubic unboundedness is algebraically equivalent to succinct quadratic feasibility ($\mathsf{PSPACE}$-hard); and every rational elliptic curve $E/\mathbb{Q}$ embeds in deterministic polynomial time so that its large integral points sit at the exact global minimum of a rank-$5$ cubic program.

### Part III: Exact Boundary of Signed Cubics, Diophantine Obstructions, and Undecidability Borders (Sections 7–9)

9. **Theorems 7.1–7.2 (Non-ADE $I_3$, All-Dimension Non-Normal $I_n$, and Single-Cubic $\Sha[3]$ Embedding).** Integral solubility is unconditionally decidable for every $\overline{\mathbb{Q}}$-reducible cubic and every geometrically irreducible non-normal cubic hypersurface in every dimension $n \ge 3$ (via a unique rational double $\mathbb{P}^{n-2}$), as well as every singular-cone ternary cubic; rational solubility of any smooth plane cubic reduces unconditionally to integer solubility of a single affine ternary cubic $C(x, y, pz + 1) = 0$ (embedding $\Sha(E/\mathbb{Q})[3]$ via Selmer's $3x^3 + 4y^3 + 5(13z+1)^3 = 0$, with exact local-vertex analysis at $x^3 + 2y^3 + 4(7z+1)^3 = 0$, and rendering smooth-cubic cones decidable under finiteness of $\Sha$).
10. **Theorems 8.1–8.4 (Explicit Local–Global Obstructions and Vieta Descent).** Full proofs and formalization for the Cubic Wall $w(27x^2 + 27x + 7) = y^3 - 2$, the Fiber $166$ obstruction on $U_4 : (3x-1)y^2 + xz^2 = x^3 - 2$, Real Conjunction Impotence of degree $3$, the cubic-reciprocity family $S_2(-6k^2)$ with its $4$-coordinate counterexample $N_2(-7, 0, 35) = 171157$, and over-lattice Vieta involutions.
11. **Theorems 9.1–9.6 (Undecidability Borders, Seed-Uniform Poles, Shifted Tubes, Adaptive Cuts, and Derivative Duality).** Undecidability of adjacent cubic minima and the single-cubic two-product obstruction; purely diagonal quadratic compression assuming Büchi's problem; exact global minimal discriminant $\Delta_{\min}(E_t) = -2^8 3^4 t_{\mathrm{sf}}^6 Q_5(t)$ and seed-uniform poles on $U_4$; one-shot effective shifted-tube cutoffs without Schanuel's conjecture; the chasm between decidable uniform $p$-adic recovery and $\Pi^0_1$-complete adaptive recovery on cubic observation menus; and the sharp $r = 1$ versus $r = 2$ universal constructive spurious-zero theorem over $\mathbb{Z}^{10}$ together with the curved-cone indefinite Hessian barrier.

## Formalization status

The standalone Lean 4.36.0 + Mathlib v4.36.0 package comprises 99 modules under `Lean/CubicArithmeticBeyondMinimization/` (re-exported through `Lean/CubicArithmeticBeyondMinimization.lean` and `Lean/CubicArithmeticBeyondMinimization/Paper.lean`). All 238 audited declarations in `Lean/Audit.lean` depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, zero `native_decide`, and zero custom axioms (the six external hypotheses are typed explicitly as `Prop` parameters in `Lean/CubicArithmeticBeyondMinimization/ExternalHypotheses.lean`).

See [PROOF-AUDIT.md](papers/cubic-arithmetic-beyond-minimization/PROOF-AUDIT.md) for the exact claim-by-claim fidelity breakdown and [AXIOM-AUDIT.txt](Lean/AXIOM-AUDIT.txt) for the recorded axiom receipt across all 238 declarations.

## Reproduce

Install [elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
bash scripts/verify.sh
```

This checks `SHA256SUMS`, runs the zero-dependency exact rational and mod-$1009$ minor verifier `scripts/verify_elliptic_minors.py` for Theorem 6.3 Step 3, fetches the Mathlib cache, builds the Lean library, runs `Audit.lean`, and compares the axiom output against `Lean/AXIOM-AUDIT.txt`. Set `VERIFY_LOG_DIR` to choose the log directory, or pass `--checks-only` to run the manifest and elliptic-minor checks without running Lean.

For the Lean build alone:

```sh
cd Lean
lake exe cache get
lake build
lake env lean Audit.lean
```

To build the manuscript:

```sh
cd papers/cubic-arithmetic-beyond-minimization
pdflatex -interaction=nonstopmode -halt-on-error Cubic-Arithmetic-Beyond-Minimization.tex
pdflatex -interaction=nonstopmode -halt-on-error Cubic-Arithmetic-Beyond-Minimization.tex
pdflatex -interaction=nonstopmode -halt-on-error Cubic-Arithmetic-Beyond-Minimization.tex
```

## License

The Lean formalization and code are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.
