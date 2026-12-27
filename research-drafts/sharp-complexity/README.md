# Sharp complexity of cubic integer threshold and exact value


**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

Attribution-only edition: mathematical text unchanged; original source identities and original public edition retained at [`c7c276754de5`](https://github.com/eidetic-arithmetic/cubic-minimization-arbitrary-rank/tree/c7c276754de550fc090588382db2683c27eee942). The [credit-edition register](../../CREDIT-EDITION-2026-12-27.tsv) maps original and credited public files. Existing source registers identify the original, not the edited credit line.

**Research drafts · original research 26 December 2026 UTC · public release 26 December 2026 UTC.** Completes the proposed NEXP threshold and EXP^NP finite-minimum parity classification **using the expressly cited Alpöge–Anonymous–Claude effective arithmetic input and OpenAI Schanuel/log independence input**. The new one-real-place written result bounds the bits of an exceptional integral row by b exp((n+1/τ+log(2D))^O(1)). The claimed threshold bound is NEXP-complete and finite integer minimum parity EXP^NP-complete under polynomial-time many-one reductions; exact value and status deterministic exponential time with ordinary NP oracle. Rank-dependent time is 2^((r+2)^C)(L+2)^C for absolute C. These bounds concern value or decision, not output length of an optimizer. The companion shifted-system result handles one cycle per component under stated graph assumptions, not the general polynomial-space problem.

The four prior mathematical dependencies (constantproduct.tex, oneframe.tex, placecut.tex, threecost.tex) are reproduced byte-for-byte at their original relative paths. The [earlier complexity draft](../rank-complexity/README.md) supplies the lower bounds (spherical-circuits/hardness.tex and weighted.tex). The current public Paper 15 and private R69–R74 repair have not been modified. The arithmetic proof claims are new written arguments, not newly established unconditional classical theorems, and not fresh Lean verification.

Fresh exact check_intervals.py passed 721 polynomial remainders, 58,500 signed comparisons, 3,200 eliminations and 3,856 carry systems. Native python-flint unavailable; a portable exact SymPy matrix substitution replayed 1,588 deleted-column minors and 23,937 inverse identities from check_sharp.py. The native Witt formal projection and interpolation portions were not freshly replayed. Exact Markdown and cited TeX, no original PDF for new proofs. No independent full proof audit.

## Original source and dated research checkpoints

Source snapshot [14d4cf83792073c86fa94f1c0b28b3d5bb182447](https://github.com/Jason1649/Math/tree/14d4cf83792073c86fa94f1c0b28b3d5bb182447), pinned. The selected proof text and verification scripts have the same original Git blobs; see SOURCE-BLOBS.tsv and SHA256SUMS. Historical repository links are preserved in the exact source. Use these entry points:

- [sharp.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/complexity-next/arithmetic/sharp.md) — 2026-12-26T02:06:19Z, [782f06ffad](https://github.com/Jason1649/Math/commit/782f06ffadc896c9f33b577fbcb9cd87a2e6c98b)
- [intervals.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/complexity-next/space/intervals.md) — 2026-12-26T02:38:31Z, [49941551b6](https://github.com/Jason1649/Math/commit/49941551b6454496f836db7f4950065a4284a6c7)
- [constantproduct.tex](source/research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/Ramanujan-challenges/breakthrough-secant-real-s2/useful-tools-on-cubic/constantproduct.tex) — 2026-12-13T06:20:52Z, [0b7d3b5778](https://github.com/Jason1649/Math/commit/0b7d3b57784600ddbd33c66db51528d5f413bf32)
- [oneframe.tex](source/research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/Ramanujan-challenges/breakthrough-secant-real-s2/useful-tools-on-cubic/oneframe.tex) — 2026-12-13T03:24:24Z, [eee5eee1b0](https://github.com/Jason1649/Math/commit/eee5eee1b0437f4be2103fcaceb62bcde504570d)
- [placecut.tex](source/research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/Ramanujan-challenges/breakthrough-secant-real-s2/useful-tools-on-cubic/placecut.tex) — 2026-12-13T16:23:06Z, [ec17b8ad56](https://github.com/Jason1649/Math/commit/ec17b8ad569fbc3b01cc93a0637855139dcacd63)
- [threecost.tex](source/research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/Ramanujan-challenges/breakthrough-secant-real-s2/useful-tools-on-cubic/threecost.tex) — 2026-12-13T03:24:24Z, [eee5eee1b0](https://github.com/Jason1649/Math/commit/eee5eee1b0437f4be2103fcaceb62bcde504570d)

## Computational files

- [check_sharp.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/complexity-next/arithmetic/check_sharp.py)
- [check_intervals.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/complexity-next/space/check_intervals.py)

## December 26, 2026 UTC — signed windows and several stationary powers

[Signed quadratic costs](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/complexity-next/drift26/windows.md) give polynomial-space threshold, feasibility and bit access to optimizer/objective for the listed sparse signed-power encoding when the combined equation/interaction graph has at most one cycle per component. Individual shift lengths need no common radix; tree components admit arbitrary ordinary multipliers under stated conditions. The dense matrix version has a separate short-polynomial hypothesis. [Several powers](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/complexity-next/drift26/layers.md) gives PSPACE for the stated stationarity determinant and short remainder condition, including monic primitive determinants with roots in the closed unit disk, and an explicit unconditional subclass. It does not settle general cubic integer unboundedness PSPACE. Exact supporting cubic-drift sections (identity, flags, radix, twoscales and shift) are reproduced at the original relative paths; earlier complete [Paper 9 drift draft](../../work-in-progress/paper-9/cubic-drift/drift.pdf) remains unchanged. No private Paper 15 repair changes.

Source checkpoint 489fe4e77f (09:34 UTC); latest snapshot 7d33ba0673d4e027c8ffe1d0657c0d049c215332. Fresh original check_windows.py passed exact derivative cases (29,220,12), 36 constrained minima, (416,591) determinants/dense scalings, 45 eliminations and 320 remainder systems. No independent full proof or Lean audit, no new PDF existed.

## December 26, 2026 UTC — the one-row obstruction and short fixed pivots

**Dated research draft; exact source snapshot `5c4d7833eec64c3614aa95c1365febabb65be841`.**

- [A single congruence with a shared variable](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/complexity-next/drift26/one-row.md) gives two polynomial-time many-one equivalences to cubic integer unboundedness, including one homogeneous congruence with just one long variable, short explicit polynomial coefficients and the specified intervals. This is a reduction, not an unrestricted polynomial-space upper bound.
- [Classification of short fixed-pivot remainders](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/complexity-next/drift26/pivots.md) asserts that a sublinear-size rational polynomial representation of U^K modulo D(U), U=2^K, exists just when every nonzero root of fixed D is an integral power of two times a root of unity. The positive algorithm has bounded degree and logarithmic bit complexity for fixed D; it extends to uniform polynomial-cost construction in the stated positive case. The negative direction uses the classical S-integral product form of the Subspace Theorem, as in the earlier [public statement](../../work-in-progress/paper-9/cubic-flags/sieve-schmidt.tex); the original source's private relative citation is retained, but no newer Paper 15 repair is published. The U−3 obstruction includes long centered remainders even with short common denominators.

The Q1 single-exponential-in-rank threshold bound cited in the latest map is already present byte-for-byte in [sharp.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/complexity-next/arithmetic/sharp.md), under the stated AAC/OpenAI arithmetic inputs. It does not give expanded optimizer-size bounds. The new [checker replay](REPLAY-2026-12-26-1249.txt) passed 655,360 quotient tests (22 equalities), 292 addresses, six packed products with 728 corruptions excluded and 336 cleared congruences. No complete independent proof or Lean audit.

## Witt extraction continuation — 27 December 2026 UTC

**Jason Gray and Nick Etz. Research drafts.** The [width lemma](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec27/witt-width.md) gives multiplicity propagation along powers of a Witt unit when the monomial degrees lie in a controlled interval. The [projection theorem](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec27/witt-projection.md) claims a high-order locus projects to bounded-degree equations in the initial digits; it gives an algebraic extraction step for the earlier arithmetic criterion. The requisite arithmetic auxiliary construction and the unrestricted rank-six polynomial-bit bound remain open. These mathematical drafts do not establish either claim unconditionally.

Pinned Math source `528505190a3273b96715814a7986933d5d4a7eae`. The linked earlier arithmetic criterion is already available in this collection at the same mathematical text (credit-only public edition). [Fresh finite checker replay](REPLAY-2026-12-27-WITT.txt). No independent full proof or Lean audit.
