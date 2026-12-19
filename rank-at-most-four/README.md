# Cubic integer minimization through recession rank four

Jason Gray · December 2026

The two papers address exact minimization of a rational polynomial of degree at most three on the lattice points of a rational polyhedron. The recession rank bounds the dimension of the span of the recession cone. The ambient dimension is arbitrary.

| Read in order | Manuscript | LaTeX |
| --- | --- | --- |
| 1. *Computing Cubic Integer Minima on Polyhedra of Recession Rank at Most Three* | [PDF, 6 pages](papers/rank-three/Cubic-Integer-Minimization-Through-Recession-Rank-Three.pdf) | [Source](papers/rank-three/Cubic-Integer-Minimization-Through-Recession-Rank-Three.tex) |
| 2. *Decidability and NP-Completeness for Cubic Integer Minimization in Recession Rank Four* | [PDF, 11 pages](papers/rank-four/Decidability-and-NP-Completeness-for-Cubic-Integer-Minimization-in-Recession-Rank-Four.pdf) | [Source](papers/rank-four/Decidability-and-NP-Completeness-for-Cubic-Integer-Minimization-in-Recession-Rank-Four.tex) |

The first paper constructs the optimizer through rank three. The second uses that result on lower-dimensional slices, extends the optimizer through rank four, and proves NP-completeness of the binary threshold problem. The rank-four paper includes the norm-certificate argument needed for its complexity bound. The 75 Lean modules from the rank-three release occur byte for byte among the 279 local modules in this package.

## Reproduce the verification

Install Git and elan, unzip the archive, and enter the directory containing this README. The first command downloads the pinned dependencies and compiled Mathlib cache. Run both commands from that directory.

```sh
lake exe cache get
sh verify.sh
```

The project pins Lean 4.19.0 and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The manifest pins the transitive packages. The script builds the shared project, runs the original rank-three checks including the two executable example tests, audits the rank-four statements and the raw rank-three input theorems, then replays the declarations of all 279 local modules in the Lean kernel. The axiom checks allow only `propext`, `Classical.choice`, and `Quot.sound`. The [verification transcript](verification/Transcript.txt) records the results.

Each Lean process holds about 5 GB of memory, almost all of it the Mathlib import. On a machine with less than several GB per core, the default parallel build can stop with a spurious module failure that disappears on retry. Build with `LEAN_NUM_THREADS=1 sh verify.sh` in that case.

To verify file integrity on a system with GNU coreutils, run `sha256sum -c SHA256SUMS` from this directory.

To typeset the manuscripts with pdfLaTeX, run the corresponding command twice from the directory containing the TeX file. The rank-three command selects scalable Latin Modern fonts for microtype.

```sh
# papers/rank-three
pdflatex -jobname=rank-three '\AddToHook{class/article/after}{\RequirePackage{lmodern}}\input{Cubic-Integer-Minimization-Through-Recession-Rank-Three.tex}'

# papers/rank-four
pdflatex Decidability-and-NP-Completeness-for-Cubic-Integer-Minimization-in-Recession-Rank-Four.tex
```

## From the papers to the formal statements

| Result | Where to look |
| --- | --- |
| Rank-three optimizer and strict positivity | [RankThreePaper.lean](Lean/RankThreePaper.lean), especially `exactMinimum`, `strictPositivity`, and `checkedAnswer`. The three possible outcomes are an empty lattice feasible set, unboundedness below, or a minimizing integer vector in the original coordinates. |
| Rank-three statements for a matrix of inequalities and polynomial coefficients | [EndToEndManuscriptVerification.lean](Lean/EndToEndManuscriptVerification.lean), especially `solveFromCoeffs_correct` and `strictlyPositiveFromCoeffs_correct`. |
| Rank-four optimizer, threshold, and positivity from the input coefficients | [RankFourPaper.lean](Lean/RankFourPaper.lean), especially `optimizer_correct`, `threshold_correct`, and `strictlyPositive_correct`. The underlying termination and correctness proof ends in [CubicRankFourOptimizer.lean](Lean/CubicRankFourOptimizer.lean). |
| Short certificates and polynomial gate count | `RankFourPaper.threshold_certificates`, [CubicRankFourShortWitness.lean](Lean/CubicRankFourShortWitness.lean), and [CubicRankFourBinaryVerifier.lean](Lean/CubicRankFourBinaryVerifier.lean). |
| Threshold NP-completeness in variable ambient dimension | [CubicRankFourThreshold.lean](Lean/CubicRankFourThreshold.lean), especially `rankFour_threshold_NP_complete`. The formal reduction from three-literal satisfiability produces instances of recession rank exactly four. |
| Fixed-orthant corollary on ℕ⁴ | `RankFourPaper.threshold_padding` proves the equivalence obtained by adding a fourth nonnegative cubic coordinate. The ternary hardness input to this particular corollary is Wei’s theorem, cited in the second paper. |

The manuscript files match the copies in the [research tree at the packaging revision](https://github.com/jasongray1649/Math/tree/160dd2945894d9b0b9a39b7762031b41701c7b7a/research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Cubic-Integer-Optimization).
