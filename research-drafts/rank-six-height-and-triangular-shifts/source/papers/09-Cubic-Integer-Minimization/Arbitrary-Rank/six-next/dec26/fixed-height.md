# Twenty integer rows for the fixed triangle

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Objective and notation](fixed-jets.md#1-exclusion-at-both-edges) · [Replay](check_fixed_height.py)

## Exact points through a million decimal places in the height

**Theorem.** On the nonnegative integer orthant there are exactly **28** points with
$$
              0\le n\le 10^{1\,000\,000},\qquad f\le 1/4 .
$$
There are 25 at height zero, with $-36\le36f\le8$. The entire positive-height list in the checked range is

| $n$ | $X$ | $Z$ | $Y$ | $V$ | $W$ | $36f$ |
|---|---|---|---|---|---|---|
| 1 | 0 | 0 | 0 | 0 | 0 | 9 |
| 1 | 0 | 0 | 1 | 1 | 0 | $-7$ |
| 1 | 0 | 0 | 1 | 1 | 1 | $-1$ |

The proof covers all determinant branches together. Its upper endpoint is finite. The [general effective bound](../general/diagonal.md#1-a-uniform-statement-for-arbitrary-scales) does not give a numerical comparison here.

## An explicit width

Set $a=\sqrt[3]2$, $b=\sqrt[3]3$, $p=(1,a,a^2,b,b^2,ab)$, $c=(0,5,4,1,2,3)$, and $U=(n,X,Z,Y,V,W)$. Write
$$
 U_i/p_i=n-c_i/6+d_i,\quad d_0=0,\quad M=\max |d_i|.
$$
Use the three triples $(n-1,x,z),(z,w,v),(v,y,n)$ in normalized coordinates $(x,z,y,v,w)=(X/a,Z/a^2,Y/b,V/b^2,W/(ab))$. Each norm equals the sum of its arguments times half the sum of the three squared differences.

For $n\ge2$ each norm is at most $3n/4+1/4\le n$. Thus $x,z$ are within 2 of $n-1$, and $y,v$ within 2 of $n$. For $n\ge6$, $z+v\ge2n-5\ge n$, so $w$ is within 2 of $z$ and $v$. In particular $M\le5$. For $n=1$, $x^3+z^3\le1$. For $n=0$ the first norm is $-1+x^3+z^3+3xz$, so $x^3+z^3+y^3+v^3\le5/4$. Throughout $0\le n\le5$ one has $0\le w<n+5$, since otherwise $w(w-v)^2/2>3n/4+5/4$.

Let $Q(d)$ be $3/2$ times the sum of the nine squared differences of errors on the triples. The first and last endpoints have zero error. The constant offsets along the three triples are the consecutive triples
$$
 (-1,-5/6,-4/6),\quad(-4/6,-3/6,-2/6),\quad(-2/6,-1/6,0).
$$
With offsets included the same sum, weighted by $3/2$, equals $Q(d)+3/4$. Indeed the middle point of each triple has offset equal to the mean of its neighbors, and the endpoint contributions cancel at shared vertices. Each variable is at distance at most two edges from a fixed endpoint. Cauchy gives $M^2\le4Q(d)/3$. Replacing each triple sum by $3n$ therefore gives
$$
             |f-nQ(d)|\le(1+M)(Q(d)+3/4).
$$
For $n\ge256$ first use $M\le5$ to get $(n-6)Q(d)\le19/4$, whence $M\le1/2$. A second application gives $(n-3/2)Q(d)\le11/8$. Since $\max p_i<21/10$,
$$
          |U_i-p_i(n-c_i/6)|\le3/\sqrt n.                       \tag{1}
$$

## Exact exclusion intervals

Put $S=2^s$, $P_i=\lfloor S p_i\rfloor$. The checker verifies these integers by cubing. For any integer row $r$ put
$$
 z_r=\sum_{i>0}|r_i|,\quad A=|r\cdot P|+z_r,\quad
 D=\operatorname{dist}\left(\sum_i r_i c_i P_i,6S\mathbb Z\right)-5z_r.
$$
Suppose $A,D>0$. The following inclusive interval contains no admissible height $n\ge256$:
$$
 \left[\left(\left\lfloor\frac{36 S z_r}D\right\rfloor+1\right)^2,\
             \left\lfloor\frac{D-1}{12 A}\right\rfloor\right].           \tag{2}
$$
Indeed $n|r\cdot p|\le nA/S<D/(12S)$ and $3z_r/\sqrt n<D/(12S)$, while the constant offset in $r\cdot U$ has distance at least $D/(6S)$ from the integers. This contradicts integrality by (1). No determinant or independence condition on the rows enters.

## Replay

Run `leancap-run python3 -B check_fixed_height.py` in this directory with python-flint 0.9.0 and gmpy2 2.3.2.

* Below 256, use $s=48$ and enumerate within 8 of the floors of $P_i(n-1)/S$ for $X,Z$ and $P_i n/S$ for $Y,V$, and within 20 of the corresponding floor for $W$. The rough bounds above imply these ranges, including at $n=0$. Drop a partial sum of the outer norms only when it already exceeds $3n/4+1/4$. The omitted terms are nonnegative.
* From 256 up to $2^{18}-1$, replacement of $p_i$ by $P_i/S$ costs less than $1/\sqrt n$. The interval of radius $4/\sqrt n\le1/4$ permits at most the nearest integer in each coordinate. Check its squared distances and evaluate the [integer polynomial for $36f$](check_big_visit.py) with $m=1$.
* From $2^{18}$ onward use the twenty precisions $s=b+160$ in the script. At each step select an interval (2) containing the next unchecked integer. The last endpoint had bit length 3,416,667. The final comparison uses the actual endpoint.

To find candidates, scale the first column of the matrix with rows $(P_i,S e_i)$ by $2^b$, with $e_0=0$ and the other $e_i$ the five standard vectors. Apply half the scaling recursively on truncated entries, lift the resulting row operations to the parent matrix, then do the remaining half. This avoids a multi-million-bit direct reduction. All truncation and lattice reduction happen in the search. The proof reads only the resulting integer coefficients and the exact root enclosures.
