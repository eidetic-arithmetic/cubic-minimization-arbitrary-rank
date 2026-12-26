# Sharp complexity of cubic integer threshold and exact value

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
