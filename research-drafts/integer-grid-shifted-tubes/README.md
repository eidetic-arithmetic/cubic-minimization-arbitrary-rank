# Integer-grid shifted-tube bound — separate formal implication

**Mathematical research draft.** The one-shot integer-denominator theorem was written **17 December 2026, 18:19:35 UTC** ([99477581](https://github.com/Jason1649/Math/commit/99477581ca24d9d2e3945b63d5da62879c7f6a4e)). The independent grid-specific Lean reduction and its kernel replay were recorded **21 December 2026, 07:50:39 UTC** ([49737cfc](https://github.com/Jason1649/Math/commit/49737cfcbdce6d7fd47eccb8bec64cf1b7472223)). **Public draft: 25 December 2026.** This is a companion to the [23 December correction notice](../../beyond-minimization/THEOREM-9-4-NOTICE.md), not an alteration of Theorem 9.4, the published paper, or its existing Lean statements.

[Exact Lean source](GridTube.lean) · [Original replay record](grid-tube.txt) · [Algebraic-ray manuscript](https://github.com/eidetic-arithmetic/cubic-septic-rank-transition-and-algebraic-rays/tree/main/research-drafts/algebraic-ray-optimization) · [Source-object manifest](SOURCE-BLOBS.tsv) · [Checksums](SHA256SUMS)

## What has actually been proved

Let $r=n+1$ be the number of rationally independent ray coordinates after projection. Set $z=hX$ integral with **positive integer** $h$, $u_i=d_{i+1}/d_0$, and $M$ at least the maximum of $h$ and the infinity norm of $z$. The finite short-row cover assumption concerns every input with

$$
|z_0|\,h\,M^\delta\prod_{i=0}^{n-1}|z_{i+1}-u_i z_0-(a_{i+1}-u_i a_0)h|\le1.
$$

It supplies some row $v\cdot z=bh$ from a *fixed finite list* of integral rows with $v\cdot d\ne0$. It has no free real-vector version, or dependence on tube width and ray parameter.

`GridTube.from_short_rows` normalizes the rows and proves the abstract row bound. `GridTube.grid_bound` assumes $B,q\ge1$, positive $\delta$, nonnegative $\beta$, $F=\beta n-1-\delta>0$, and the stated bounds on the entries and tube residual. It verifies the finite trigger at $M=3Dhq$, obtaining

$$q\le C h^{(n+2+\delta)/F}B^{n/F}.$$

The actual denominator exponent contains the extra $\delta$. With the finite cover supplied, taking a sufficiently small positive (delta) relative to the desired tolerance yields the intended shifted-point exponents. The historical receipt reports the standard Lean axioms for both proof terms. This release did not independently rebuild Lean.

## Obtaining the cover on paper, and what remains

The written argument uses the [numerical EffectiveSubspace statement](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups/src/Statements/EffectiveSubspace.lean#L20-L73) and [its supplied proof](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups/src/Statements/EffectiveSubspaceProved.lean#L4-L21), credited to Alpöge, Anonymous and Claude.

Project onto independent real algebraic ray coordinates and homogenize ((z,h)), divide by the coordinate gcd, and use the independent frame consisting of the two coordinate pivot forms (Z_0,Z_r) and the (r-1) transverse forms. In a fixed normal closure, assign inverse-conjugated coefficient tuples at each infinite place so evaluation on a rational vector restores the chosen embedding. Ordinary absolute values at complex places require multiplicity **two**; the sum of infinite-place multiplicities is the field degree. The grid small-product hypothesis implies the absolute homogeneous product bound on the primitive vector and hence the weighted normalized product bound used by the numerical theorem with a sufficiently small positive saving. Below its height threshold a two-coordinate elimination supplies a short row; above it the theorem supplies a short projective normal. Normalize that normal by a nonzero entry, take traces of the ratios (the selected coordinate is the field degree), and clear bounded denominators. This yields a bounded-height nonzero integral row annihilating the rational vector. Enumerating the finite bounded rows supplies the transverse cover; a row supported only in the last coordinate cannot annihilate an input with (h>0), and independence of the ray coordinates makes the remaining pairings nonzero. This is a written reduction based on the named external theorem, not a fresh Lean derivation of the number-field theorem or a concrete implemented row-height algorithm.

No Schanuel premise enters that reduction. The original unrestricted-real premise is impossible, and allowing a real or rational varying denominator instead of a positive integer is not a valid replacement. The number-field extraction, normalization, projection and computable constants require independent specialist checking and further formalization. No unconditional full repair of the public theorem or its corollaries is asserted.

To reproduce the recorded Lean proof, build the public companion at its pinned import revision [cda0a8d7](https://github.com/eidetic-arithmetic/cubic-minimization-arbitrary-rank/tree/cda0a8d7766c30b9bdc519d9a7c1cbc942ee80d9/beyond-minimization/Lean), place the compiled companion and Mathlib on LEAN_PATH and this folder first, run `lean -DautoImplicit=false -o GridTube.olean GridTube.lean` followed by `leanchecker -v GridTube`. The historical receipt is reproduced exactly; it covers the conditional arithmetic implication only.
