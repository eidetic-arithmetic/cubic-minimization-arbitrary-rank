# Fixed convex quadrics with additional free coordinates

**Jason Gray and Nick Etz · Eidetic Arithmetic · 28 December 2026 (UTC).** Research draft continuation of [One square or two?](One-or-Two-Squares.pdf). Retains both authors and existing acknowledgment of OpenAI Codex assistance.

**Source pin:** `622aa8cfbe4957de0aafd22ed4c27f77b23808fb`, dated 28 December 2026. [One-versus-Two.tex](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/square-boundary/One-versus-Two.tex) and [check_guard.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/square-boundary/check_guard.py) are exact source copies. No matching original PDF at the selected source pin; the historical ten-page [PDF](One-or-Two-Squares.pdf) is a different edition and remains unchanged.

## Stated theorem and scope

Fix a rational convex quadratic constraint `q(z) = z^T A z + b^T z + c ≤ 0` (or, separately, its equality) on a rational affine lattice. Substitute the lattice first. Allow any finite number of additional integer coordinates absent from the constraint. The manuscript claims exact rational cubic minimization is decidable precisely when the lattice domain is empty, the linear term vanishes on `ker A`, or `rank A≤1`. The uniform algorithm on this side also decides coercivity and supplies polynomial escape for unbounded inputs. Otherwise (nonempty domain, rank at least two and a nonzero kernel-linear form), a fixed number of extra coordinates allows a family with c.e.-complete unboundedness and negative-value tests. Equality requires its own nonempty lattice domain; the inequality may have no lattice point on its boundary.

The proof uses the minimum attainable integer slack, a Schur-complement projection into two integral readings, and a distinguished polynomial lift in a fixed congruence class. For the constructed standard-paraboloid family the exact scalar image is the nonnegative integers on negative inputs (coercive with unique origin minimizer), and all integers on positive inputs, with an integral polynomial right inverse of sharp degree `3d` in the specified d-slot circuit presentation and pointwise positive definite free-variable quadratic part. Positive instances of the padded family have infinite integer fibres, not finite fibres. The general inequality with positive minimum slack is tightened at the integer level; real convexity assertions concern the effective epigraph.

This is a statement with additional free coordinates, not a classification for each preassigned finite dimension. It does not solve the bare single-cubic problem, unrestricted polyhedral rank-six minimization, or all moving-guard/zero-cost variants.

## Verification and provenance

The private source update reports five integral polynomial sections, a mixed form with step 76, and one inequality whose boundary has no lattice point. The exact checker tests 500 noisy table identities on five guards and includes five polynomial sections and margin comparisons. It also contains fifteen zero-lift regression cases for related constructions; those cases do not establish a new zero-cost classification here. The checker uses SymPy and the standard library. Run it at its published path with `python3 -B check_guard.py` from the containing directory. This export verifies byte identity only; no fresh checker replay, PDF build, full independent analytic audit, Lean verification or exhaustive priority claim is made.

| Source | Original and public Git blob | SHA-256 |
| --- | --- | --- |
| [One-versus-Two.tex](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/square-boundary/One-versus-Two.tex) | `03a99129ed6616e27364f02aa0e8ec130a70cbea` | `7c67c85a7170ec55c6640bb963437f6ae3b90322cf6c2058e23df32edc1b9921` |
| [check_guard.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/square-boundary/check_guard.py) | `e38510c8e1e949bf2f8881e57e6bd74ed6717121` | `d24bb25a31d6506a9b56ebca6b057068c1da21b11265fda6ed02d65774beff2a` |

