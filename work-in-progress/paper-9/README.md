# Paper 9: Cubic integer minimization in arbitrary rank

> **Working drafts for review.** These are the staging versions of the boundary-flags manuscript and its drift companion; they do not replace the separately released paper or the existing Lean packages. The arbitrary-rank computability result has explicit arithmetic inputs. The draft sources describe their verification scope; the files were copied, not independently compiled or replayed for this publication.

- [Cubic integer minimization in arbitrary rank (PDF)](Cubic-Integer-Minimization-Boundary-Flags-and-Coupled-Units.pdf) · [TeX source](cubic-flags/cubic-flags.tex)
- [Cubic integer unboundedness and succinct quadratic inequalities (PDF)](cubic-drift/drift.pdf) · [TeX source](cubic-drift/drift.tex)

Both source trees include their local TeX inputs. Compile the main files from their respective directories. Bibliographic references to work not yet public are retained as references only.


## Stronger qualitative obstruction: finite nonlinear bands

[Section 20, exact staged proof](cubic-flags/rigidity.tex) contains a stronger result than the polylogarithmic accepted-input count in the separate Beyond Minimization paper, Theorem 2.2(iii). It treats one rational cubic sublevel on integer points of a rational polyhedron, allowing Presburger restrictions and a Presburger output relation.

- Theorem 20.1: if all accepted outputs lie in a fixed-width band around one fixed real polynomial of degree at least two, with positive first coordinate, the accepted set is finite.
- Theorem 20.3: every one-dimensional irreducible component of the Zariski closure of the accepted outputs is a rational affine line; in particular, lying on a curve without a line component forces finiteness.
- The subsequent theorem gives an obstruction to multiplication with bounded error.

These proofs use the qualitative classical cover and density arguments in the same source tree, not the assumptions (F), (U), or (S). The stronger statements are already present in the archived PDF and the exact source. They are written research proofs and have not been independently formalized at this generality. The earlier public polylogarithmic bound remains separately documented.


## 26 December verification restoration

[Five missing verification scripts restored and drift citation corrected](VERIFICATION-NOTICE-2026-12-26.md). See that notice for exact source identities, replay scope and run instructions.
