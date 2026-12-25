# The Cost of Composing Arithmetic Observations

Jason Anthony Gray, December 5, 2026. Prepared with assistance from OpenAI’s ChatGPT.

[Paper (PDF)](Typed-Observation-and-Stationary-Returns.pdf) · [Self-contained LaTeX source](Typed-Observation-and-Stationary-Returns.tex) · [Proof audit](PROOF-AUDIT.md) · [Verifier](verify_release.py) · [Exact certificate](certificate.json) · [SHA256 manifest](SHA256.json)

## Current decision bounds

For every bounded-below rational cubic in six native coordinates whose leading form is a sextic field norm traced to the rationals through a quadratic field, both threshold conventions are decidable. The input is the ordinary cubic itself. The centroid recovers the field presentation. Arbitrary lower-degree terms, shared rational walls, affine lattices and finite congruences are allowed. The total score alone must be bounded below. A full-carrier rank-six contact plane with trivial polar radical has two alternatives. Its nonsplit case is exactly the field case above. Its split case is a pair of true cubic norm fields and admits the same decision on certified comparable positive ends. This theorem supplies an effective bound for **one** accepting point. The last numbered steps of the paper identify which other rank-six forms still need an arithmetic return theorem.

For the sparse planar PSD problem, the space bound is 3^(r/2) poly(L), with r the joint cube-class rank and L the ordinary input length. It improves to PSPACE for the entire class whose Hessian coefficient matrices span at most two rational dimensions, independently of r. For the fixed slope ∛2, equality at a rational normalized threshold is impossible. Deciding the strict side at every sparse parameter in polynomial space remains open. The expanded rational implementation returns a witness for arbitrary rational ellipses clipped by rational walls.

## Results

For six typed operations the paper gives the semantic result, all observational alternatives in the stated presentation class, a description-length rule and the relevant certificate or integer-search charge. The three comparison diagrams construct actual exact affine readouts for the four-modulus ghost, local Smith counts and integral tensor compression. At mark three, integral two-block witnesses realize mass 136 while pure products require 160. The half-shifted cubic-irrational square supplies an exact empty zero fiber alongside strict feasibility at every positive margin.

For the residual with slope the cube root of two, a single odd dyadic multiplier and the extreme residues of its first N multiples recover the two Farey neighbours. A local determinant and denominator test certifies both endpoints. At parameter 1/26 the complete candidate pairs are (5,4) and (29,23), both rejected. More generally, planar sparse-radical PSD strict feasibility reduces in polynomial space to at most one bounded dyadic positive-definite quadratic integer search with bit-addressable coefficients. The remaining search can involve exponentially long words. Compact-space construction of the modular extrema, or a compact-space solver for the general ellipse, remains open.

The threshold driver implements exact real sublevel diagnosis, complete bounded-box search, rational translation descent and compatible additive splitting on Smith cosets. It retains all joint walls until an integer-domain equivalence is verified. It can also close covered quadratic norm terminals. For the norm equation X²−2Y²=1 the supplied unit, wall and congruence fixture first returns on its accepting half-orbit at exponent 7, at (114243,80782). Both signs of the norm-restricted score slack vanish identically there. A more general theorem and executable checker treat supplied affine recurrences with positive real exponential bases and polynomial Jordan terms. The results require verified terminal coverage for a global threshold conclusion.

## Reproduce

Use Python 3.10 or later. No package installation is needed for the checks.

```sh
python3 -B verify_release.py
python3 -B verify_release.py --costs
python3 -B verify_release.py --certificate certificate.json
```

The default command verifies the committed manifest, regenerates the canonical JSON in memory and compares exact bytes. It checks the 13 planar parameters, the 81-point strict/weak dyadic perturbation, native Smith reductions, real quantifier alternation, return bounds and semantic corruptions. The script does not write into the release unless given an explicit output path. To obtain a second copy, run `python3 -B verify_release.py --emit /tmp/typed-observation-certificate.json`. The manifest authenticates the release relative to the pinned Git commit; the mathematical checks recompute identities independently of that digest.

For a custom composition trace, pass a JSON document shaped like the top-level `trace` member of the certificate to `python3 -B verify_release.py --trace TRACE.json --costs`. Each polynomial is a list of pairs giving a sorted variable-index multiset and a rational coefficient string. The next index after the spatial coordinates denotes the distinguished field generator. The report gives the separate compact-JSON byte counts of the specification and evidence objects, full node bytes, residual coordinate counts, explicit replay degree, point magnitude bits, the signed threshold margin when applicable, and outstanding oracle calls. Byte counts of separately framed objects need not add to the full-node byte count. The universal bit-code convention in the paper is a separate theoretical encoding.

The callable driver `thresholds.threshold(n,walls,score,level,plan)` accepts the branches `real-box`, `box`, `discover`, `radical`, `split`, `line` and `pell-cover`. The verifier contains executable examples. `real-box` diagnoses the real sublevel, obtains and checks a radius by real quantifier elimination, and enumerates the box. `box` checks a supplied exterior refutation. `discover` searches exhaustively for rational preordering identities and is intended for a bounded real sublevel. Unsupported branch data raise an exception. The driver distinguishes a returned point, a proved empty sublevel (`None`) and an inapplicable rule.

With a normal TeX Live installation, compile the single source twice or use `latexmk -pdf Typed-Observation-and-Stationary-Returns.tex`. The committed PDF is included in the manifest. Compiler versions, font maps, timestamps and PDF identifiers can affect rebuilt PDF bytes. No Lean build is required.

## Source snapshots

The starting continuation, residual note, Projects A and B roadmap, and prior-results index were read against [the same repository snapshot](https://github.com/jasongray1649/Math/commit/4f2beddb6c23243adcf053bd13c427a99de58282). The earlier terminal-convergent navigation and compact lattice access results are distinguished from the modular-extremum and planar dyadic reductions in the paper. The upstream unrestricted cubic complexity and high-rank bounded-threshold questions remain open here.

## Fixed-slope navigation

The fixed-slope locator now has an unconditional square-root space bound in the expanded endpoint width. The ordinary sparse length still controls the promised polynomial-space results for compressible prefixes. The executable references reconstruct brackets, infer anonymous run lengths and compare the first 256 orders to independent enumeration.

## Rank-six geometry and fibers

For real semialgebraic sublevels the paper decides existence of a finite rational slab cover and computes the least possible number of rows. It classifies the necessary cubic contact directions face by face. For every bounded-below cubic of recession rank six a separate native reduction leaves wall slices and one five-integer crossing problem involving the rounded square root of a quadratic. The polynomial, walls and threshold remain available for exact comparison. The Python release checks the finite rational calibration stage, 15,376 fiber minima and the equality regressions.

## Returns beyond finite affine covers

The paper proves a return algorithm at every threshold for two positive weighted norms from linearly disjoint cubic orders of signature (1,1), with a lower bound on the real embedding of each nonzero admitted block, arbitrary shared rational walls and congruences. An explicit threshold-two example has accepted interior crossings outside every proposed finite union of rational slabs. A separate supplied genus-two curve with one degree-seven puncture has exactly one native point. Its occurrence as a stationary component of an actual cubic remains an additional hypothesis. The eight numbered steps and their status are at the end of the paper.

## All-level tests and boundary checks

The bounded-below threshold is also decidable in any dimension whenever some algebraic level of the cubic factors geometrically. The factorization can occur at a different value from the target. The paper detects the class and reconstructs native witnesses with their joint walls. On a separate pair of coupled norm-one shells the code proves that the weak shared wall admits just one point and that its strict version excludes every point. The planar statement now covers every signed sparse parameter and both strict and weak comparisons.

## Rational thresholds and separated sums

For every nonzero parameter in a real cube-root circuit, the normalized fixed-slope score at any rational pair with nonzero second coordinate is irrational. In particular the strict and weak lattice problems coincide. The proof reduces equality to a rational point on the Mordell curve Y² = X³ − 16. A separate integral representation detects mixed-sign sparse inputs on which the denominator cutoff has only linearly many bits, even with arbitrarily many independent radicands.

## One prescribed Farey cap for planar PSD feasibility

Every ordinary sparse planar PSD instance, including weak boundary attainment, is decidable in deterministic space 3^(r/2) poly(L), where r is the dimension of the input cube classes modulo cubes. After ordinary wall slices, one Farey bracket at a power-of-two cap reconstructs an exact Lagrange basis. A thick body supplies a witness by rounding. A thin body needs at most twelve integer lines. For arbitrary bit-addressed rational walls the separate support-triangle formulation gives a square-root expanded-width bound.

## Rank-six curvature and field traces

A native lower bound forces a positive-semidefinite limiting Hessian even on real sequences that go arbitrarily deep into all walls. A finite rational curvature certificate turns this into explicit lower-rank slices, including every bounded-below perturbation of the symmetric 3-by-3 determinant. For a nonsplit sextic trace of a relative cubic norm, an explicit rank-six threshold has exactly zero and the powers of one cubic unit as its native solutions. One shared wall excludes them all while leaving a full sector of real zeros. For any number of norm blocks in a common cubic field, the paper reconstructs the entire set of exponent tuples as a finite union of semilinear sets.

## Two-dimensional Hessian pencils and an executable rational solver

Expand the Hessian alone into its independent cube classes and compute the rational span of the resulting symmetric matrices. Span at most two gives PSPACE regardless of the number of input radicands, the affine tilt or the shared walls. Rational ends permit periodic rounding. Irrational ends of a rational pencil are quadratic conjugates, and their continued-fraction digits can be regenerated in compact space. For an expanded rational positive-definite input, run python3 -B rational_ellipse.py --instance input.json to return a point or an empty result. Each ellipse is entered as [a,b,c,d,e,f] for ax²+bxy+cy²+dx+ey+f; see the loader for walls, signed thresholds and rational entries. Run python3 -B rational_ellipse.py --cross-check to repeat 200 independent comparisons.

## An effective cutoff at an isolated degree-seven contact

A rational cubic in six variables has a sole real zero ray with coordinates proportional to the first six powers of the positive seventh root of two. The ray escapes every finite set of fixed-width rational slabs. Nevertheless every fixed threshold on the stated cone has an effective finite integer search. The source and certificate give the twenty cubic coefficients and a rational lower bound for the transverse curvature.

## Recognizing a sextic norm trace from a rational cubic

The polar tensor reconstructs its quadratic centroid and the relative cubic algebra and distinguishes a field from a product. In the field case all signatures admit a threshold decision with a separately native-bounded quadratic perturbation. A nonsynchronizing numerical example has relative norm-one units of periods 156 and 624 on the seed modulo five. The proof treats congruences, exact ratio equalities, shared walls and one-witness bounds.

## Arbitrary quadratic terms up to a repeated stationary ratio

With only a lower bound for the total native score, two mixed places force uniformly bounded complex coordinates outside a finite core and rational wall strips. A simple stationary root gives a bounded original wall slack. If the quadratic vanishes on the real stationary plane, minimizing the remaining transverse quadratic yields an explicit concave function of the ratio. Its zero intervals produce a rational translation of the leading cubic. The verifier checks full translated polynomial identities on 84 interpolation nodes and the corresponding affine lattice and wall offsets.

## A threshold with an unbounded negative perturbation

In the field generated by the real cube root of two and the square root of two, one explicit quadratic perturbation takes the values −12n² on the native cone. The full cubic score has precisely two points at or below zero. A proved cutoff leaves 12,376 ordinary integer tuples. A second example has an irrational repeated limiting ratio and reconstructs the rational slice reading 3(a₀−b₁). Both computations are replayed by the verifier.
