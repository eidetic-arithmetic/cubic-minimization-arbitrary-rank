# Computable transverse integer-row cover


**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

Attribution-only edition: mathematical text unchanged; original source identities and original public edition retained at [`c7c276754de5`](https://github.com/eidetic-arithmetic/cubic-minimization-arbitrary-rank/tree/c7c276754de550fc090588382db2683c27eee942). The [credit-edition register](../../CREDIT-EDITION-2026-12-27.tsv) maps original and credited public files. Existing source registers identify the original, not the edited credit line.

**Research draft — publicly archived December 26, 2026 (UTC).** Jason Gray's research program; original research checkpoint(s): **2026-12-26 00:03:08 UTC**. Exact original commit(s): [2454ab226c43fff39cb78f5a80362f039f0ce098](https://github.com/Jason1649/Math/commit/2454ab226c43fff39cb78f5a80362f039f0ce098). Source snapshot: `5d4b23dea4` (2026-12-26 00:41:57 UTC); this archive preserves the source blobs rather than re-dating the mathematics.

Constructs an explicit symbolic row cap and finite affine integer row cover from the stated numerical Effective Subspace Theorem, common real algebraic power basis and saving parameter. It handles normal-closure embedding multiplicities and primitive integer coordinates, and feeds the row family into the shifted-grid height theorem. This addresses the row-cover obligation for the integral grid with h and hX integral. It does not validate the earlier unrestricted-real premise or avoid the numerical Subspace input, and does not independently solve unconditional arbitrary-rank minimization. The Lean source replay recorded by the original author checks the implication with numerical Subspace Statement as a parameter; the field/budget interface and final explicit constant are on paper/Python, not all formalized. Fresh Python regression below, not a fresh Lean replay.

Read the dated note and GridRowTheorem.lean; the source GridTube.lean is included in its original relative location. The original shell replay requires the shared Math Lean workspace as well as pinned public commit 7cf798fa. See the earlier [integer-grid shifted tube draft](../integer-grid-shifted-tubes/README.md).

## Original source files

- [2026-12-25-transverse-rows.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/transverse-rows/2026-12-25-transverse-rows.md)
- [GridRowBudget.lean](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/transverse-rows/GridRowBudget.lean)
- [GridRowCover.lean](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/transverse-rows/GridRowCover.lean)
- [GridRowFormHeight.lean](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/transverse-rows/GridRowFormHeight.lean)
- [GridRowFrames.lean](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/transverse-rows/GridRowFrames.lean)
- [GridRowNorm.lean](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/transverse-rows/GridRowNorm.lean)
- [GridRowSubspace.lean](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/transverse-rows/GridRowSubspace.lean)
- [GridRowTheorem.lean](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/transverse-rows/GridRowTheorem.lean)
- [GridRowTrace.lean](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/transverse-rows/GridRowTrace.lean)
- [check-lean.sh](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/transverse-rows/check-lean.sh)
- [test_transverse_rows.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/transverse-rows/test_transverse_rows.py)
- [transverse_rows.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/transverse-rows/transverse_rows.py)

The manuscript is preserved in the original Markdown/source format; no new PDF or full independent proof certification is claimed. Additional exact sources in the package are listed in SOURCE-BLOBS.tsv.

## Fresh verification at publication

**test_transverse_rows.py:** six tests passed. The original Lean replay is noted above; not freshly executed.

These finite checks are not proofs of the general theorems or a substitute for independent review. The SHA256 manifest covers this package; the source blob register records exact source identities.
