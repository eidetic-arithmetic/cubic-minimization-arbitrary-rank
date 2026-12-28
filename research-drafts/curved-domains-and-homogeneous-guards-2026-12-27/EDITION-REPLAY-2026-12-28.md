# One square or two? Edition recovery and public replay

**Jason Gray and Nick Etz · Eidetic Arithmetic · 28 December 2026 (UTC)**

Research draft supplement. The 10-page [PDF](One-or-Two-Squares.pdf) and [standalone TeX source](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/One-or-Two-Squares.tex) remain unchanged. OpenAI Codex assisted with historical retrieval, proof reconstruction and checking. This is not a referee report, Lean certification or exhaustive priority search.

## Provenance

- The standalone source entered Math main at `ac3243fd5dc6f02d52326fe84790f9122f26e7c2` (27 December 06:47:47 UTC), Git blob `98abc17c0ceda3c970981b85651b64130634d185`.
- The public [PDF edition of 27 December 06:52:55 UTC](https://github.com/eidetic-arithmetic/cubic-minimization-arbitrary-rank/blob/f8b6b7272a2c70de0e042bc499d6a19df1c8ba2f/research-drafts/curved-domains-and-homogeneous-guards-2026-12-27/One-or-Two-Squares.pdf) is 227,799 bytes, Git blob `cf49c3a74d1fc1e61eae47285ce36370f5b05a30`. Jason Gray and Nick Etz were already credited in its title and PDF metadata.
- The exact [public TeX export at 08:35:46 UTC](https://github.com/eidetic-arithmetic/cubic-minimization-arbitrary-rank/blob/bdf99a780dde6b86d04cb1aa375529266f19bdc5/research-drafts/curved-domains-and-homogeneous-guards-2026-12-27/source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/One-or-Two-Squares.tex) matches the original source blob. The initial [PDF receipt](AUDIT-RECEIPT.md) reported that the TeX was unavailable with the original supplied PDF; the later export and this recovery establish the source match.
- Recovery commit `678711b8030ddcaf78b6773c78a1f58436a09c25` dated 28 December 00:35:07 UTC compared the source edition at `92631c35d917de4bc5bd499d54b1ae37c99bc971`. The source report says a fresh pdfLaTeX build had different PDF bytes, but Poppler 25.03.0 extracted identical layout text (including references and all ten page breaks). This identifies text, not the original build environment. File dates document edition chronology, not outside priority.

| Object | SHA-256 |
| --- | --- |
| Original TeX | `9a7fbe503b3fb6e2ef077017c1408ed4a405fe1eb5632b46e9b5405950175a2d` |
| Original credited PDF | `1bd4710324f12a3bc3796212c5e5effa76e6a135300d770d09b9295b0b2ba4f3` |
| Both extracted layout texts in the historical replay | `57021f1343e66614ede69241e11229ca0a59166a6a3f6dda322644e03ec85af9` |

The [adversarial audit](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/square-boundary-audit.md) distinguishes the original rank-two construction subtracting the scale M, from the second (Horner) construction subtracting X. The latter gives a polynomial right inverse and a sharp escape degree 3d for its d-slot circuit family. The minimum algorithm for one squared coordinate covers arbitrary free dimension; the rank-two hardness is for a specified fixed domain and varying input family, not classification of all rank-two inputs. This is not undecidability for one bare unconstrained cubic. The later one-free-coordinate and mixed-dimensional variants solve different questions under their own hypotheses.

## Public historical replay subset

The source recovery replayed fourteen scripts. Twelve of those scripts are already available in the public edition; the other two and their separate research variants are not included here. [Recorded output for the twelve public scripts](REPLAY-EDITION-2026-12-28.txt) is an exact ordered excerpt of the source-reported transcript, with excluded sections removed. No new independent execution or Lean replay in this export is claimed. This export independently verified all twelve public checker blobs and SHA-256 hashes against the recovered historical sources, the PDF and TeX byte hashes, and the credited note differences. The exact archived PDF is already in the collection; no duplicate upload.

| Historical object | Original Git blob | Public Git blob | Public SHA-256 | Relation |
| --- | --- | --- | --- | --- |
| [One-or-Two-Squares.tex](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/One-or-Two-Squares.tex) | `98abc17c0ceda3c970981b85651b64130634d185` | `98abc17c0ceda3c970981b85651b64130634d185` | `9a7fbe503b3fb6e2ef077017c1408ed4a405fe1eb5632b46e9b5405950175a2d` | Exact |
| [one-square.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/one-square.md) | `93ee64824d160d52f9ccae2d69259edd45719fd3` | `37211f84066ca62a5505492f3b77e7b8b1f34184` | `97f01bda5156cbf3ba47ba4e9f742d0b8abbd5ebeeb527256155ec5c1743f9c9` | Attribution-only heading; otherwise identical |
| [two-guard.md](source/papers/10-Signed-Cubic-Equations/gram/two-guard.md) | `717ce7c3d736d355eda8ddd9e901287c08b99c53` | `b3bc9010319143fb2be12f4767069bb535e0c42a` | `aa5e56712ab127dea141a27f3eb527cc704ef8be8c6997e3ab5eee281d010590` | Attribution-only heading; otherwise identical |
| [square-boundary-audit.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/square-boundary-audit.md) | `c5acc5ab337c0c6ce08fc6fdf4797accc51f2af1` | `c5acc5ab337c0c6ce08fc6fdf4797accc51f2af1` | `f3c6a36a3fba652002310006a5ef27d0a3910344630bfa4eea9e588bfe1002c2` | Exact |
| [check_one_square.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_one_square.py) | `e5f6c484cea9d2a0bad9c8f40f7a89e87e07b6ee` | `e5f6c484cea9d2a0bad9c8f40f7a89e87e07b6ee` | `69ad6c5b4aa9b522ac58d431afc79921e5cb0cd64ac26d905b6fe3fb7376f6a9` | Exact |
| [check_two_guard.py](source/papers/10-Signed-Cubic-Equations/gram/check_two_guard.py) | `c20d9932963977105110aac50b8bd8e0045472e3` | `c20d9932963977105110aac50b8bd8e0045472e3` | `a359f12385b2bd070d0d5c4ca213d7304e1d671bef9cd9abf747d63a660e46ef` | Exact |
| [check_square_boundary.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_square_boundary.py) | `cd83389d4a7407998e9f7c6f1d71183633c3fd07` | `cd83389d4a7407998e9f7c6f1d71183633c3fd07` | `7432335c6d86ed4abd9107f70176cd6f9229e6bb42e518e96250008c1eb9346d` | Exact |
| [check_small_certificates.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_small_certificates.py) | `040623e871bf34628fb2c97bae4e72bc63bcd7e2` | `040623e871bf34628fb2c97bae4e72bc63bcd7e2` | `4446fc6ea9987de830312338c67cb7aa9878a354314f1ba7bc019ed458030030` | Exact |
| [check_two_free.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_two_free.py) | `453ff22d31d3e70fc73cfd0e2f219d648be6e104` | `453ff22d31d3e70fc73cfd0e2f219d648be6e104` | `385e34ee1a42121ebfcbb33a0bd2ca90f4685faec17b843ce84c63da314c26ce` | Exact |
| [check_one_free_hard.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_one_free_hard.py) | `06b633e1cdc40c108c6cbba9979a00d9d7551af9` | `06b633e1cdc40c108c6cbba9979a00d9d7551af9` | `93907cdb6e5ec4467bd51f53f96db3116a1f9addfcbbc977a05282eba20fba7d` | Exact |
| [check_one_free_section.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_one_free_section.py) | `b8da323a5d3f2ae35380a0cb4a386c04ca0006b5` | `b8da323a5d3f2ae35380a0cb4a386c04ca0006b5` | `e51ec63d30d79a75f832e8a3a3a5594d24a6f183e17dbebb59abdf989265f2b5` | Exact |
| [check_zero_cost.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_zero_cost.py) | `863cd11e950fc9803e4a8d3b023c600b830005d8` | `863cd11e950fc9803e4a8d3b023c600b830005d8` | `fd51780c0f851768bbb7b2f06eb70ca536635bf7ba09a5a7d3a159ca335f7588` | Exact |
| [check_binary_base.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_binary_base.py) | `d2e21fa4196a408d33ea25dbd2decc566f2a4454` | `d2e21fa4196a408d33ea25dbd2decc566f2a4454` | `51070647901971eebfd96377f8e0c9be287e0d000ab576640ed82b268c54fd1c` | Exact |
| [check_scalar_image.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_scalar_image.py) | `27a5dffcace411027b492b1c12a1c794f95597cb` | `27a5dffcace411027b492b1c12a1c794f95597cb` | `c87471e1c0b6f9abe685037811b8256300c59ef79ae1763d2aa7189b56386f0d` | Exact |
| [check_constant_directions.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_constant_directions.py) | `3c2252f3d63bdb4abee8857d9657de4b7479f462` | `3c2252f3d63bdb4abee8857d9657de4b7479f462` | `961728981e0a716a30b13324df807c3f8230e82289f0e54a23e0f6d35ff8a772` | Exact |
| [check_moving_directions.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/check_moving_directions.py) | `fe54164bf616c418c407ca5cf281b1a3c73a3596` | `fe54164bf616c418c407ca5cf281b1a3c73a3596` | `6aff6f930443a74628c2a90f0996fed35a01b97191af7e15fe9eef4289615615` | Exact |

`one-square.md` and `two-guard.md` retain their prior credited public headings. Their original private SHA-256 hashes are respectively `695f895a9229aaa92e028ff378f5020e722d8d1de3a3f40a1ef29ecbd33c0681` and `3fe8d541da8cadbdd52abaf2762c223eaec60859c12511a0b9f7c2f5536d71c1`; the public contents match the originals after deleting only the attribution heading and following blank line.

Run from this draft directory:

```sh
python3 -B verify-edition.py
python3 -B verify-edition.py --rebuild --replay
```

The first command checks public file hashes. The second optionally replays twelve scripts and compares rebuilt layout text and recorded arithmetic transcript. Dependencies: Python 3.10+, SymPy, python-flint, latexmk/pdfLaTeX and pdftotext. Historical replay reported Python 3.12.14, SymPy 1.14.0, pdfTeX 1.40.26, latexmk 4.86 and Poppler 25.03.0. Rebuilding writes only to a temporary directory. Exact transcript is sensitive to toolchain versions. The verifier is a public-archive adaptation of the recovered replay harness; it is supplied for reproduction, not a claim of execution in this export.

This update intentionally preserves all original public files and earlier editions. No mathematical extension or additional private source material is released here.
