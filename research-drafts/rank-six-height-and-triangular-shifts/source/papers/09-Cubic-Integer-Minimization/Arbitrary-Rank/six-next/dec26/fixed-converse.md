# Vanishing of the mixed determinant forces a radical edge

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The two branches](fixed-mixed.md#keep-the-mixed-edge)

Use the integer coordinates $n,X,Z,Y,V,W$ and errors $r,s,d,e,w$ of the linked calculation. Write
$$
 t=n-1/2,\qquad D_a=XZ-2t(n-1),\qquad D_b=YV-3tn,
                   \qquad J=XY-tW.
$$

**Theorem.** At every sufficiently high nonnegative integer point with $f\le1/4$ and $J=0$,
$$
                         D_a D_b/t\in\{-1,0,1,2\}.
$$
If $36f$ is divisible by three or $f\le-1/12$, then $D_a D_b=0$. In particular at $f=1/4$ the mixed equation $J=0$ implies $D_a=0$ and the first branch of the [mixed-edge theorem](fixed-mixed.md#keep-the-mixed-edge). The height thresholds are effective.

**Proof.** Since $XY=tW$ we have
$$
                     D_aD_b/t=ZVW-3nXZ-2(n-1)YV+6t n(n-1),
$$
an integer even though $t$ is half-integral. By the [transverse expansion](fixed-mixed.md#keep-the-mixed-edge), $J=0$ gives $w=r+d+O(n^{-1/2})$. Furthermore
$$
                  D_aD_b/t=6(r+s)(d+e)+O(n^{-1/2}).
$$
For $w=r+d$ the extremal quotients of $6(r+s)(d+e)$ by the positive definite transverse quadratic $q$ are $-2,10/3$. Indeed the characteristic polynomial of the relative matrix on $(r,s,d,e)$ is $x^2(x+2)(x-10/3)$. Since $q=f+3/8+O(n^{-1/2})$, the integer lies between $-5/4$ and $25/12$ up to a vanishing error. At $f\le-1/12$ the endpoints improve to $-7/12$ and $35/36$. These bounds give the two lists by integrality.

If $3\mid36f$ then $3\mid V$ by the [integer cubic formula](fixed-mixed.md#keep-the-mixed-edge). The displayed integer is therefore divisible by three, leaving only zero. At the exact level $1/4$, $n$ is odd, so $D_b\ne0$. This proves the assertion. $\square$

The [check](check_fixed_converse.py) verifies the polynomial identity and both endpoints.
