# Stationary tubes after rank five: rank-six height inputs and triangular shifts

**Research drafts · original research 26 December 2026 UTC · public release 26 December 2026 UTC.** This extends the [computable transverse row cover](../computable-transverse-row-cover/README.md) and the [recognized rank-six stationary return class](../rank-six-stationary-returns/README.md). The [already public dependent-ray stopping notes](https://github.com/eidetic-arithmetic/cubic-septic-rank-transition-and-algebraic-rays/tree/main/research-drafts/dependent-ray-classical-stopping) supply the complementary unit and cap arguments.

The diagonal theorem extracts effective linear exceptions at one real place using the stated rational-point inequality through dimension n−1, and the moving-grid exponent T≪m^(14/3+ρ)B^(10/3+ρ) for six independent coordinates. The four-coordinate reduction of rank-six minimization invokes the rational-point case of the cited effective truncated Vojta theorem through dimension four. This is not an unconditional classical rank-six result. The triangular nonic example classifies shifts and bounded rational polynomials on real tube ends, exposing a limitation of bounded norm polynomial methods; it does not disprove the existence of an effective last height. General classical rank-six decision is still open.

Original Markdown proofs and exact script. Fresh check_triangle.py passes energy projections, 27 planes, 36 secants, character checks. No full analytic or Lean audit, no source PDF existed.

## Original source and dated research checkpoints

Source snapshot [14d4cf83792073c86fa94f1c0b28b3d5bb182447](https://github.com/Jason1649/Math/tree/14d4cf83792073c86fa94f1c0b28b3d5bb182447), pinned. The selected proof text and verification scripts have the same original Git blobs; see SOURCE-BLOBS.tsv and SHA256SUMS. Historical repository links are preserved in the exact source. Use these entry points:

- [diagonal.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/general/diagonal.md) — 2026-12-26T01:54:30Z, [b594d09842](https://github.com/Jason1649/Math/commit/b594d09842741cc5750aa0c0cae8e70a7cc71d83)
- [four.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/general/four.md) — 2026-12-26T01:54:30Z, [b594d09842](https://github.com/Jason1649/Math/commit/b594d09842741cc5750aa0c0cae8e70a7cc71d83)
- [triangle.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/general/triangle.md) — 2026-12-26T01:25:07Z, [c6b2e9713f](https://github.com/Jason1649/Math/commit/c6b2e9713fea4734552cd258e7e824c771813731)

## Computational files

- [check_triangle.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/general/check_triangle.py)

## December 26, 2026 UTC — variable grids, last visits and typical height

- [Sharp return scale](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec26/grid.md): for six independent algebraic coordinates at the cubic width, largest last height on denominator grids M–2M scales as M^(14/3) B^(10/3) when the shifted line lacks a rational point, versus M^4 B^(10/3) when it contains one, up to subpowers. Any prescribed open error patch and exact denominator are allowed. General n formula and rational projection specified.
- [Last visit distribution](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec26/last-visit.md): for the fixed shifted rank-six triangle the jth largest height at level 1/4 is M^(14/3+o(1)) j^(-2/3); explicit leading constant in the stated intermediate range, with exact least denominator counted once.
- [Typical-height law](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec26/typical.md): fixed power separation between maximum and typical scale; relative probability formula using actual translated unimodular lattice and correlated prime deletions. For the triangle typical scale M^4; no random diagonal-orbit equidistribution assumed. Effective results use the named rational-point inequality from OpenAI's Theorem A (see the exact earlier diagonal proof); the corresponding classical results are ineffective. The three-shift band argument is reproduced in the body; no dependency on unpublished scratch.
- [Square-root residue reduction](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec26/residue.md): exact equivalent cubic norm and divisibility equations for the shifted rank-six triangle, outside a computable initial box; does **not** bound the common last height.

Original proof/source checkpoints ad9a007531 (09:13 UTC), 2b11a6e599 (10:31), a97ae9c1ef (10:35), cffc1e6362 (10:42). Verified exact earlier diagonal/triangle dependencies already public at unchanged blobs. Fresh original four checks passed: grid scales and primitive residual tests; triangle/volume/moments/grid maxima; joint lattice and residue deletion checks; forward, discriminant, converse and archimedean norm identities. No independent analytic audit or Lean certification. General unconditional fixed-grid rank-six classical decision remains open. Exact source snapshot 7d33ba0673d4e027c8ffe1d0657c0d049c215332.
