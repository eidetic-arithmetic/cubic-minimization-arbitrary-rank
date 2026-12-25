# Proof audit

The statements below refer to the numbered sections of [the paper](Typed-Observation-and-Stationary-Returns.pdf). The general results are mathematical proofs. The [standard-library verifier](verify_release.py) checks supplied instances and includes complete decision procedures for the stated threshold branches. No Lean module is part of this release.

## Status of the requested roadmap steps

| Step | Established here | Remaining obligation |
|---|---|---|
| 1 | The fixed-slope decision uses two certified Farey endpoints. Their addressed construction costs square-root expanded space. | Polynomial sparse workspace on every parameter, or a direct strict-sign decision. |
| 2 | Exact rational equality exclusion, explicit end-to-end workspace and polynomial-space navigation on multiple input subclasses. | A uniform polynomial bound in sparse input length. |
| 3 | A single prescribed Farey bracket recovers an exact lattice basis. The expanded rational solver returns a native witness for fully clipped ellipses. | Polynomial-space decision for arbitrary bit-addressed ellipses. |
| 4 | Strict and weak sparse planar PSD feasibility use 3^(r/2) poly(L) space. Hessian span at most two gives PSPACE independently of r. | General three-dimensional coefficient span. |
| 5 | Five-coordinate native residual, effective real contact flags, field-of-definition bounds and a geometric classification of full-carrier contact planes. | Effective arithmetic classification of every escaping native residual. |
| 6 | Threshold decision for all sextic field norm traces with arbitrary lower terms, for the symmetric determinant, and for the other proved subclasses. Effective isolated-degree-seven exclusion with a leading budget. | A return or exclusion theorem for the other rank-six leading forms and lower terms. |
| 7 | The sextic class is recognized intrinsically by its rational centroid and relative norm tensor. | Uniform certification of all remaining frames and exceptional branches in higher ranks. |
| 8 | On each class with a decision algorithm, enumeration on YES yields a computable bound for one witness. | Such a bound on every bounded-below input. |

## Generation, necessity and reconstruction

| Experiment | Generation | Necessary information | All alternatives under the declared reading |
|---|---|---|---|
| Rational affine substitution | Substitute the map into every score, wall and integrality predicate | Native feasibility requires the image lattice condition | Scores differ by the degree-bounded vanishing ideal of the tested image; input domains must have the same pullback |
| Independent product and sum | Form the disjoint-coordinate product and append an addition | Both domains must be nonempty to recover factors; independent optimization requires a product on the current coset | Labeled tuple readings recover marginals; sum decompositions differ by opposite constants per connected component of the domain incidence graph |
| Shared field | Give the real image of each generator and check its polynomial and isolator | A common ordered embedding, with every vector and dimension counted | With numerical coefficients retained, the minimal field is the generated subfield; compatible extensions and presentations give the same readings |
| Free-real Schur elimination | Exhibit a PSD square completion and a compatible center | A nonzero null-direction component of the linear term gives negative infinite fiber infimum; walls using the hidden coordinates must be treated | Every finite uniform PSD extension has the residual plus a hidden PSD form about an affine center, modulo kernel shifts |
| Integer projection | Emit a threshold relation, a checked fixed-query witness or an outstanding oracle call | A hidden binder does not settle feasibility; at equality every positive-weight square must vanish | A single-cut reading fixes the occupied-fiber support. All rational weak cuts determine the infimum and the rational-endpoint attainment bit. At an explicit zero level, Smith coordinates give every native minimizing lift |
| Carry-free readings | Map the free parts of the admitted-relation groups by quotient | Changing the four-modulus relation set can release an observable beyond identity and floors | Prescribed measurements cut out an affine integer kernel; the full rank-six space, five marked directions and explicit sixth direction are checked at 6, 10, 15, 30 |
| Matrix conversion | Truncate the pointed index simplices for cumulative local counts | The counts at every prime and depth are necessary for factorization | The whole family recovers all nonzero Smith factors. At one depth only the count survives. Local exponent multiplicities add under direct sum and convolve under tensor product |
| Tensor compression | Retract the bounded evaluation-table simplex to paired witnesses, then take the mark | Each vertex must lift at equal cost; each full witness must dominate its chosen image | Every selection of a same-mark, no-more-expensive paired witness, fixing paired inputs, gives one such retraction. Mark equality lifts are all minimizing vertices |
| Test ellipse | Decode the two endpoints from extremal residues | Any interior denominator is too large; a primitive vector outside their bracket has error greater than the margin | Every feasible vector is a positive multiple of an accepted primitive endpoint, subject to its own strict norm test |
| Threshold descent and returns | Enumerate certified boxes, wall slices, Smith labels and stationary branches | Coverage of every native alternative is required for NO; each recursion lowers dimension | Each accepted representative lifts by its integral chart; every norm solution has a unique strip seed, with both exponent directions tested. On an orbit the admissible indices have a finite prefix and a periodic tail |

These classifications concern specified observations and admitted presentations. For example, arbitrary values assigned to a disconnected component of a score decomposition must still be realizable by the allowed polynomial type. The functors act on the indicated diagrams. The tensor comparison uses an explicit tie convention. It does not furnish a symmetry-invariant selection of optimizers.

## Complexity ledger

The rational model charges numerator and denominator words. The explicit-field model additionally charges the dense defining polynomial, real isolator and every power-basis coordinate. The compact model charges rational leaves, gates, references and guards. General compact signs use the existential real graph; the test interpreter may materialize a supplied common field and uses a deliberately elementary irreducibility check. Its running time is independent of the paper’s polynomial-time expanded-field verification bound using standard field algorithms. The per-node CLI ledger reports actual wire sizes under its stated JSON convention.

A displayed native point consumes its coordinate words. A native zero-fiber proof may instead be a Smith divisibility obstruction. A strict existence proof may use density with a certified margin. In the repeated-squaring example a linear-size circuit has a positive attainable margin whose realizing coordinate has exponentially many bits. This example gives no small-separation lower bound for an ordinary sparse cube-root sum.

The planar reduction's input is an ordinary explicit sparse list. The dyadic target has bit-addressable, potentially exponentially long coefficient words. The general transfer handles rational kernel directions by wall descent, handles negative and neutral irrational kernel recession using rounding or density, and certifies a bounded real sublevel in the other cases. An algebraic norm bounds every nonzero grid value on the resulting box. Adding a signed vertical bias and a smaller positive curvature preserves the desired acceptance at zero as well as both strict signs elsewhere. Solving the resulting succinct two-dimensional integer search is open in this work. The reference tests materialize small specimens.

The explicit-field strict quadratic NP theorem, quantitative real component radius, compact sign primitive and integer division depth have cited dependencies. The modular-extremum reduction has no assumption on the continued-fraction digits of the cube root of two. No algorithm for compact extrema, unrestricted cubic PSPACE upper bound, general compact NP certificate or general high-rank bounded-threshold decider is claimed.

## Finite evidence and failure tests

The release tests all 900 ordered residue pairs in the ghost construction, identifies 177 admitted pairs and computes rank six. Evaluation at 1, 6, 10, 12, 15 and 30 has an integral inverse on the six exhibited generators, proving saturation and giving a minimum six-reading calibration. The field tests exhibit the embedding of the real cube root of four as the square of the cube root of two, and check twelve independent prime-valuation pivots giving common degree 531441. At two primes the verifier checks Smith polynomial addition and convolution against actual block and Kronecker matrices. At tensor mark three, isolated-coordinate evaluations imply an absolute coefficient sum at most eight for any paired witness of mass at most 136. Exact enumeration of the 200 candidate arrays and their sign evaluations verifies the joint lower bound. Integral compression justifies passage from the full to the paired problem.

Thirteen planar parameters include rational cutoff equalities and the two ordinary irrational parameters 19(∛2−1)/20 and 9(∛2−1)/10. The verifier checks a unimodular bracket and compares it with complete denominator search using exact field signs. The dyadic positive-curvature fixture has 13 negative, two zero and 66 positive lattice scores. The two original zeros must pass precisely the weak convention. An expanded cutoff of order N or a checked bracket of length proportional to log N carries no short-description guarantee.

Real sign-table elimination distinguishes real negative escape, a bounded real sublevel and a bounded-below score with an unbounded real sublevel. In particular it diagnoses the unbounded zero end of xy²+y on the nonnegative quadrant. Exterior polynomial identities independently check the unit-disk box. A proposed direction that changes the score, removal of a mixed wall, and omission of a Smith label are tested through exact identities or counter-witnesses. Additional exact Smith tests cover all 625 two-by-two matrices with entries from −2 through 2, including singular and zero matrices. Every computed basis change has an integral inverse.

The norm example checks every reduced seed and both directions, and reports the period and first return on each. An incompatible residue has no return on any branch. A separate globally covered example verifies the outside-the-union identity before invoking the terminal theorem. The spectral example has coordinates (2^k,k,4^k), a vanishing difference between two growing terms, a wall and a residue condition. The first accepted index is 6. The checker verifies the seed and recurrence identities before trusting an expansion. General stationary curves with no proved exhaustiveness or with unresolved oscillatory bases remain outside this theorem.

Twenty-nine semantic corruptions and illegal operations are rejected. These include inconsistent field generators and isolators, a false cube root or division by zero, an incorrect square completion or negative weight, an omitted integrality guard, weak-to-strict substitution, a hidden oracle charge, a broken Farey determinant or residue, removal of parameter cases, a false curvature count, a false real recession class, removal of a Smith coset, an invalid coverage identity, a wrong norm period, a false spectral recurrence and a shared wall blocking the separate minimizers. Structured corruptions are serialized anew before semantic validation. The default command separately verifies SHA256 and byte-for-byte regeneration of the canonical JSON against the committed copy.

## Reproducibility boundary

The certificate describes specific input data. SHA256 detects byte changes relative to the pinned manifest; the commit pins the manifest itself. The default run verifies all listed files without writing into the directory. Full real quantifier elimination, square-certificate discovery, coset enumeration and complete seed search are correctness-oriented reference implementations; their running time can be large. A rejected certificate or unsupported decomposition does not answer the mathematical threshold question.

## Fixed-slope navigation

The square-root space estimate applies the deterministic multitape time-to-space simulation to a total one-bit language on explicit input. Virtual input access is substituted afterwards. Finite Python runs test endpoint identities, compressed patterns and strict Farey cuts. They use expanded arithmetic. The 2,048-digit single run uses a transformed slope. The fixed cubic has no known uniform polynomial run or grammar bound in this analysis. The arbitrary-power lower bound pertains specifically to the stated word grammar.

## Rank-six geometry and fibers

The flag-cover theorem uses effective real quantifier elimination and connected analytic cells, followed by rational linear algebra. The executable checks the finite linear stage on explicit flag spans. A real obstruction concerns coverage of the whole real set. An endpoint descent can preserve a witness even when that set has no finite cover. The rounded-root formula is an exact native reduction on all rank-six charts; the remaining five-coordinate search is nonlinear. Rank-five decisions on the slices and quadratic sign-disagreement decisions on the full crossing sheet import the theorems cited in the paper. The tests exhaust the stated finite coefficient and interval grids. None implements the full rank-five or two-quadratic decision theorem.

## Returns beyond finite affine covers

On a fixed positive norm shell, balancing one real embedding lists all seeds in a bounded box. Periodic congruences apply independently to the two exponents. An interval of leading ratios gives constructive return, a separated pair of bounds cuts off one exponent, and equality uses a Baker–Wüstholz bound or an exact relative norm. This gives a computable one-witness bound for the specified coupled class. The executable checks 96 seed round trips, 120 modular returns, and a shared-wall return. It does not implement the general logarithmic-forms bound. In the separate curve example, the code verifies both Bezout readings, valuations, the split residue and all 42 rational-root calculations. The six native readings define a supplied curve model. No ambient stationary cubic realizing that model is assumed. The underlying unrestricted sparse planar workspace bound and the general rank-six residual return remain open.

## All-level tests and boundary checks

Projective elimination detects all geometrically reducible levels. At a rational exceptional level use an integer linear times quadratic product, or three conjugate linear factors and an exact three-reading Presburger image. Two nonrational conjugate levels force dependence on at most two rational linear readings. Rational quadratic and rank-three subproblems use the published lower-rank decisions. The verifier checks 31,857 product cases, 8,192 six-coordinate points and 1,331 cubic norms. For the coupled norm certificate it exhausts both complete balanced seed boxes, proves exponent caps (4,1), and tests all ten pairs. Reciprocal-integer cutoffs in the planar proof exclude equality on the top denominator by irrationality.

## Fixed-slope boundaries and input separation

The odd-degree extension argument applies to guarded real cube roots. The paper proves the Mordell obstruction by an ideal and unit descent followed by rational halving and strict numerator decrease. Its exact verifier checks the cubic norm, halving identity, mod-two unit classes, duplication gcd regressions and both attainable exceptional degrees. An example over a real square-root extension attains the excluded boundary and checks the representation hypothesis. The Stieltjes certificate checks the one-sign condition on a real interval via an exact polynomial test. The equivalence between short sign-coherent presentations and short inverse-gap bounds is a size equivalence. It does not establish either uniform bound.

## Whole-plane workspace accounting

The axial reduction uses ordinary wall normals. Its postprocessing keeps the original walls and sign. The real height estimate uses only a bounded number of chosen coefficients in any arithmetic expression. Candidate signs can require O(3^(2r)L) precision; only the bracket call uses the time-to-space simulation and its explicit word width is O(3^r L). The numerical tests compare reduced bases with independent exact Lagrange reduction and exercise integer line clipping. The proof uses the neighboring manuscript for the alternative support-triangle interface with long wall normals.

## Nonlinear rank-six and common-field returns

Centered differences at native neighbors and mean-zero lattice rounding prove the global Hessian obstruction. The seven integral stencils for the symmetric determinant give an explicit rational certificate. In the sextic benchmark the norm-one search examines an exhaustive real-embedding seed box of 166,375 candidates. Native walls and congruences are tested after normalization. The shared-field sign trees distinguish cancellation of a whole trace from cancellation of just a leading approximation, and compress adjacent exponent gaps with congruence residues intact. These are existence and full-orbit results on the stated classes.

## Unconditional Hessian-pencil decision

The compact CF digit routine stores a quadratic polynomial of bounded discriminant, its distinguished root and a short step counter. The proof controls the initial nonreduced states and performs prefix matrix products by addressed balanced circuits. The exact pencil tests include genuinely irrational ends and both feasibility outcomes. The full rational ellipse solver uses expanded arithmetic with ordered algebraic roots and an independent exhaustive test suite. Its successful finite runs are separate from the compact-space proof.

## Fields of contact and an effective septic exclusion

The Plücker field of a leading contact flat has exactly one real place and odd degree at most two to the transverse codimension. A full-carrier plane in six coordinates with trivial polar radical has geometric form XYZ + UVW. For an isolated full-carrier degree-seven contact under a bounded leading budget, integer linear annihilators of size O(H^(1/5)) give a displacement lower bound of order H^(−2/5). Positive transverse curvature gives the upper bound O(H^(−1/2)). The fixture checks the polar gradient, every leading minor of the shifted five-dimensional Hessian, all ten wall coefficients and the cubic remainder bound. Arbitrary lower terms require a separately justified bound on the leading budget.

## Recognizing and deciding genuine sextic norm traces

Polarization and rational linear algebra recover the quadratic centroid, followed by a relative cubic norm test. An independently sheared basis recovers a conjugate action. The split negative control has the same rational centroid rank and a zero divisor in the reconstructed relative algebra. All 216 ordered entries are checked. The all-signature return proof distinguishes absence of a positive-semidefinite Hessian, cyclic synchronization, and a two-dimensional relative-unit group with dense real ratios. In the last case effective logarithmic inequalities apply only off an exact equality, whose rational solution space is computed separately.

## Lower-order drift and positive ratio walls

The proof bounds transverse displacement before using shell units. Rational rounding of stationary rays forces nonnegative quadratic drift on the feasible interval. The shell construction uses the difference lattice when adding a point to an affine coset. A simple positive root at an artificial sector endpoint gives a slice only if it is also a genuine endpoint of the full interval of native recession walls. The 289 original/translated wall tests include a half-integral shift and a nontrivial mod-three restriction.

## All signatures and arbitrary lower terms

The final sextic theorem assumes only that the total rational objective is bounded below on its native domain. It uses the rank-five decision on proper slices. In the remaining mixed signature, all double roots force simultaneous bounds on the complex coordinates and on the difference of the two real readings at the root ratio. To prove the second bound, native torus recurrence tests the minimum of a strictly convex four-real-variable quadratic while preserving every original active wall and the chosen affine coset. The cubic-equalizer branch constructs a rational row by a real-place interpolation idempotent. The rational-equalizer branch reconstructs a rational square modulo a unique directional derivative from the orbit of nine embedding pairs. In both cases bounded values of the row give finitely many genuine lower-rank slices. The 512 sign patterns and rank-six derivative test check the transport calculation. Field recognition and the return theorem are mathematical algorithms. The executable verifies the listed rational and algebraic fixtures.

## Full-carrier contact planes

The real Hermitian block decomposition forces the quadratic centroid to be real or split. A base-field factor in either relative cubic algebra would confine one or both real contact axes to a proper rational subspace. Full carrier therefore selects true fields. In the split case the comparable-sector proof allows a wall to be supported on just one field. Effective coverage is needed for a global decision. The two rational projector dimensions and the shared-threshold norm-pair example are independently checked.
