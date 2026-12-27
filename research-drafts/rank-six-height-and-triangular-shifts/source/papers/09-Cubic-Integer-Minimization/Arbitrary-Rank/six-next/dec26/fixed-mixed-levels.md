# A last height on the entire mixed determinant

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [Integer product restriction](fixed-converse.md) · [Zero product](fixed-jets.md#1-exclusion-at-both-edges) · [Exact checks](check_fixed_mixed_levels.py)

## The six nonzero cases

Take the [fixed shifted triangle](fixed-height.md#an-explicit-width) with
$a=\sqrt[3]2$, $b=\sqrt[3]3$ and nonnegative integral entries
$(n,X,Z,Y,V,W)$. Set $t=n-1/2$ and
$$
     D_a=XZ-2(n-1)t,\qquad D_b=YV-3nt,\qquad J=XY-tW.
$$

**Theorem.** There is a computable bound on $n$ for every such point with
$f\le 1/4$ and $J=0$. The proof uses integer divisibility and polynomial
identities on a rescaled real level. In particular it needs no general
Diophantine height estimate.

For high visits put $k=36f$ and $c=D_aD_b/t$. The [converse theorem](fixed-converse.md)
gives $c\in\{-1,0,1,2\}$, with $c=0$ for $3\mid k$ or $k\le-3$.
The [degree-19 certificate](fixed-jets.md#3-the-calculation-and-the-last-height)
bounds $n$ when $c=0$. Assume $c\ne0$. Then $k\le8$ and the sharper
inequality from the same converse proof gives
$$
    -2(k/36+3/8)+o(1)\le c\le (10/3)(k/36+3/8)+o(1).
$$
The upper bound is at most $215/108+o(1)$, so $c=\pm1$.
Now $D_a(2D_b)=c(2n-1)$ is odd, forcing $n$ odd by the definition of
$D_b$. Hence $k$ is odd by the [integer formula](fixed-mixed.md#keep-the-mixed-edge).
For $c=-1$ the lower bound also gives $k\ge5$. This leaves
$$
           (k,c)=(-1,1),(1,1),(5,1),(7,1),(5,-1),(7,-1).
$$
The calculation below works for all six. The height bounds for the
preliminary steps are effective by the cited estimates and the strict
numerical margins.

## A pair of square replacements

Write $\bar X=X/a,\bar Z=Z/a^2,\bar Y=Y/b,\bar V=V/b^2,\bar W=W/(ab)$.
Divide these in turn by $t$ to obtain $\mathsf X,\mathsf Z,\mathsf Y,
\mathsf V,\mathsf W$. Use local variables
$$
\begin{gathered}
 \sigma=1/(72t),\quad h=12\sigma,\quad L=1-3h,\quad T=1+3h,\\
 \mathsf X=1-2h+24x,\qquad \mathsf Y=1+2h+24y,\qquad
 \mathsf W=\mathsf X\mathsf Y,\\
 \mathsf Z=1-h+6(p+q),\qquad \mathsf V=1+h+6(p-q).
\end{gathered}
$$
The [width bound](fixed-height.md#an-explicit-width) gives
$\sigma=O(R^2)$ and $x,y,p,q=O(R^3)$ for $R=t^{-1/2}$.
Use the exponents two and three as weights. The two equations are
$$
\begin{aligned}
 F={}&L^3+T^3+\mathsf X^3+\mathsf Y^3+\mathsf W^3+2\mathsf Z^3+2\mathsf V^3\\
   &-3(L\mathsf X\mathsf Z+\mathsf Z\mathsf W\mathsf V+T\mathsf Y\mathsf V)
                  -27Th^2-6kh^3=0,\\
 G={}&(\mathsf X\mathsf Z-L)(\mathsf Y\mathsf V-T)-36ch^3=0.
\end{aligned}
$$
Indeed $F=(f-k/36)/t^3$ and $G=(D_aD_b-ct)/(6t^4)$.
Use $P=(F+15G)/864$ and $Q=(F-9G)/864$ for the rules
$$
                p^2\longmapsto p^2-P,\qquad q^2\longmapsto q^2-Q .
$$
Both right sides have integral coefficients, weight at least six and
total degree in $p,q$ below two at weight six, by direct expansion.
Reduce $p^2$ first when both rules apply. With a weight cutoff every
branch terminates. The terms discarded above weight 43 contribute
$O(R^{44})$ since the finite expansion uses only polynomials.

## Eleven equations at the limiting point

Use monomials
$$
  72^{D-21}\bar X^i\bar Y^j\bar Z^l\bar V^m\bar W^r t^u,\qquad
   D=i+j+l+m+r+u\le21.
$$
Keep $ij=0$, $m\le2$, exclude multiples of $\bar W\bar Z^4$ and
$\bar Z\bar V\bar W$, and require
$i+2l+r\equiv j+2m+r\equiv0\pmod3$.
All 2,925 readings are rational with a fixed common denominator on the grid.
After division by $t^{21}$ their expressions are
$$
     \sigma^{21-D}\mathsf X^{i+r}\mathsf Y^{j+r}\mathsf Z^l\mathsf V^m .
$$

The [integer check](check_fixed_mixed_levels.py) supplies eleven integral
combinations for each $(k,c)$ killing all 3,074 reduced coefficients of
weight at most 42. Write $B_i$ for their weight-43 parts on the remaining
196 monomials. The original combinations are $O(t^{21}R^{43})=O(R)$,
so they vanish at sufficiently high integer visits. Replace
$(\sigma,x,y,p,q)$ by their rescaled values obtained by dividing by
$(R^2,R^3,R^3,R^3,R^3)$. These remain bounded, with $\sigma=1/72$.
At any limit point all $B_i$ and the weight-six terms of $F,G$ vanish.

Put $A=4x+p+q$, $B=4y+p-q$. The latter two equations become
$$
 AB=1728c\sigma^3\ne0,\qquad
 108\big(2A^2-AB+2B^2-24Ax-24By+96x^2+48xy+96y^2\big)
                    -(6k+81)AB/c=0 .                    \tag{1}
$$
Each power of $\sigma$ in a $B_i$ has exponent $2+3j$. Divide by
$\sigma^2$, replace $\sigma^3$ using (1), and put
$2p=A+B-4x-4y$, $2q=A-B-4x+4y$. After multiplication by
$4(1728c)^6$ these give forms $H_i$ of degree thirteen in $A,B,x,y$.

## Two coefficient restrictions give the whole span

Work in the quotient by the quadric in (1), always reducing $x^2$ by its
equation. The normal monomials of degree $d$ number $(d+1)^2$.
The swap $(A,B,x,y)\mapsto(B,A,y,x)$ preserves the quadric.

For each $H_i$, both before and after the swap, its normal form belongs
to the ideal
$$
                           (B^2,By,y^5).
$$
This is a test of exact zero coefficients over $\mathbb Q$. Multiplication
and reduction of $x^2$ preserve this restriction. In degree 18 it removes
twelve coefficients, the ones with $B$-degree zero and $y$-degree at most
four or with $B$-degree one and $y$-degree zero. The two tests together
give 24 independent equations. The 396 products of the eleven $H_i$ with
all 36 normal monomials of degree five have rank at least 337. Both rank
lower bounds are checked modulo 65519, where all denominators are units.
Consequently the products span **every** form passing the two tests, since
$361-24=337$. In particular they span $(AB)^9$. This contradicts (1)
and proves the theorem.

The proof is effective. After computing the eleven rational polynomials
on each level, impose on each one the disjunction that it is zero or has
absolute value at least the reciprocal of its fixed grid denominator.
The same limiting argument proves boundedness of $n$ on this real
semialgebraic set with the width, level and product conditions. Real
elimination computes a bound.

## Replay

Run `leancap-run python3 -B check_fixed_mixed_levels.py` here, optionally
appending one pair $k,c$ as two arguments. Use the [dependencies of the
first product check](fixed-product.md#5-reproducing-the-integer-check).

The program computes the reductions of $p^i q^j$ by increasing weight
of the output monomial. At equal output weight, the terms used in the
recurrence correspond to larger input degree, so it loops downward in
that degree. A binomial shift produces powers of $\mathsf Z,\mathsf V$.
Multiplication by $\mathsf X,\mathsf Y,\sigma$ then needs only shifts of
coefficients. The modular solve and short basis search find candidates.
All 3,074 cancellations for each row are checked over the integers.
The support checks in both orientations use exact fractions. Only rank
lower bounds use the final residue field.

This leaves, in particular, visits with all three determinants nonzero.
