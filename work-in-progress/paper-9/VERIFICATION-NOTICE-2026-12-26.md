# Verification files restored — 26 December 2026

The following five scripts explicitly cited by these archived Paper 9 working drafts were missing from the original public publication. They are restored byte-for-byte from the 26 December source edition (Math source commit `7179b60610b5eef209eb4a1e390c081812ce6995`). No manuscript revision or private repair manuscript is included. The separately released Paper 15, Lean packages and prior editions are unchanged.

Run from the source directories with assertions enabled, using Python 3 and the SymPy, mpmath and NumPy packages:

```sh
cd cubic-drift
python3 -B check_flags.py
python3 -B check_shift.py
cd ../cubic-flags
python3 -B check_running_example.py
python3 -B check_norm_type.py
python3 -B check_norm_classification.py
```

| Restored script | Citing passage | Exact Git blob |
| --- | --- | --- |
| [check_flags.py](cubic-drift/check_flags.py) | [slack and reconstruction](cubic-drift/flags.tex#L310-L312) | `092f7d11a95fe8b13af79e46c18203d5c7a21dff` |
| [check_shift.py](cubic-drift/check_shift.py) | [shift encoding](cubic-drift/shift.tex#L199-L201) | `fd1b2e2c13bc663b168459f39dc087042ab90451` |
| [check_running_example.py](cubic-flags/check_running_example.py) | [running example](cubic-flags/boundary.tex#L68-L76) | `e45be5138df767ced0f2b958516d637235831b93` |
| [check_norm_type.py](cubic-flags/check_norm_type.py) | [trilinear example](cubic-flags/triples.tex#L315-L323) | `3fd11b557b22aed342fdc7d0426514ced7fec1e4` |
| [check_norm_classification.py](cubic-flags/check_norm_classification.py) | [norm classification](cubic-flags/triples.tex#L434-L441) | `bfd82050d4b09bb81ee6d61c8870e8c7c61e0a8d` |

Four scripts have freshly passed at the exact source bytes: slack/reconstruction (250 slack systems, 2,080 modular reconstructions, 70 homogenizations), shift (412 recoveries, 12 single and 66 paired errors), running example (11 nonzero box points at level five, norm representatives 1 and 4), and classification (159 monomials of nine-variable example, dimension-eight slot space and quadratic centroid). These checks include high-precision numerical calculations, in particular the singular-value and spectral/Hermitian tests; they are not substitutes for the exact written proofs. The trilinear norm-type checker also passed at the dated source audit; its fresh run was not yet complete when this notice was prepared.

## Citation correction

In [the drift bibliography](cubic-drift/drift.tex#L40), the cited `../spherical-circuits/` sibling does not exist in this public layout. The correct public dependency is [the local price lemma in *Bounded arithmetic in cubic integer minimization*](../../research-drafts/rank-complexity/spherical-circuits/orthant.tex#L73-L117), at `../../../research-drafts/rank-complexity/spherical-circuits/orthant.tex` relative to the drift source directory. The archived PDF and TeX are retained unchanged. This is a citation and reproducibility correction, not a new proof.

See also the [companion scope notice](../../beyond-minimization/SCOPE-NOTICE-2026-12-26.md), which distinguishes the separately published companion's written and formal claims.
