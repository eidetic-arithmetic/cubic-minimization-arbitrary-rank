# The last visit on each denominator

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Sharp variable-grid scale](grid.md#1-the-scale-in-every-dimension) · [The fixed rank-six cubic](../general/triangle.md#1-what-persists-at-rank-six)

## A distribution for the last height

For the shifted rank-six triangle, take the **largest** first coordinate $T$ among points of least denominator $m$ in the nonnegative orthant with objective at most $1/4$. Among $M\le m\le2M$, arrange these heights in decreasing order. The $j$th one is
$$
                          M^{14/3+o(1)}j^{-2/3}
                   \qquad(1\le j\le M+1).
$$
In the range $M^\delta\le j\le M^{1-\delta}$ there is an [explicit leading constant with a power saving](#the-actual-cubic-objective). Thus the largest height and a typical height differ by a factor $M^{2/3+o(1)}$. We count denominators, each once regardless of the number of visits. The argument uses the [effective linear exceptions from OpenAI's Theorem A](../general/diagonal.md#1-a-uniform-statement-for-arbitrary-scales). As in the grid theorem, classical Schmidt gives the asymptotic statements without effective constants.

Here is the general result. Use an independent real algebraic ray $p=(1,p_1,\ldots,p_{n-1})$, algebraic shift $a$ with $a_0=0$, rational $\beta>1/(n-1)$, $n\ge2$. Put
$$
       d=n-1,\qquad e=d\beta-1,\qquad U=MB,\qquad
                   R=(M^n B^d)^{1/e},
$$
where $M\ge1$ is integral, $B\ge1$ real. Use $S$ from [Theorem 1 on variable grids](grid.md#1-the-scale-in-every-dimension). Then
$$
                        R\le S\le RM^{1/e}.
$$
Indeed for $i\le n$ with $e_i=(i-1)\beta-1>0$ the two exponents $i/e_i,(i-1)/e_i$ decrease with $i$.

Let $A$ be a fixed bounded box with nonempty interior in $\mathbb R^d$, or a solid ellipsoid of positive volume. For $M\le m\le2M$ write $H_m$ for the largest $T=x_0\ge2$ on $x\in m^{-1}\mathbb Z^n$ such that
$$
          (T^\beta (x_i-p_iT-a_i)/B)_{i>0}\in A.
$$
Use either of the following conventions throughout.

| Denominator condition | $w(m)$ | $b_n$ |
|---|---|---|
| Least denominator exactly $m$ | $J_n(m)=m^n\prod_{p\mid m}(1-p^{-n})$ over primes | $1/\zeta(n+1)$ |
| Any point on the grid | $m^n$ | $1$ |

**Theorem.** For $U$ large all $H_m$ exist. The following assertions are uniform as $U\to\infty$. For any fixed sufficiently small rational $\delta>0$ there is a $c>0$ such that whenever
$$
                        R U^\delta\le L\le S U^{-\delta},
$$
we have
$$
    \#\{m:H_m\ge L\}=
      \frac{\operatorname{vol}(A)}{e}\,B^d L^{-e}
                 \sum_{M\le m\le2M} w(m)\,(1+O(U^{-c})).             \tag{1}
$$
The interval may be empty. With $H_{[j]}$ the $j$th largest height, in **all** cases
$$
         H_{[j]}=U^{o(1)}\min\{S,\ R(M/j)^{1/e}\},
              \qquad 1\le j\le M+1 .                                  \tag{2}
$$
Here each $U^{o(1)}$ allows a multiplicative loss $O_\epsilon(U^\epsilon)$ in both directions for every $\epsilon>0$. For every fixed $q>0$,
$$
   \frac1{M+1}\sum_{M\le m\le2M} H_m^q
               = U^{o(1)} R^{\min(q,e)} S^{\max(0,q-e)} .             \tag{3}
$$
The constants are effective for fixed algebraic input, rational choices of losses and rational boxes or ellipsoids with computable algebraic data.

## A visit on every grid

First take $L=R U^{-\eta}$ with $\eta>0$ sufficiently small that $L\ge U^\eta$. In the fixed-$m$ part of [the dual lattice calculation](grid.md#2-why-just-one-projection-suffices) put
$$
                     H=ML,\qquad E=MBL^{-\beta}.
$$
Now $HE^d=U^{\eta e}$. Every nonzero vector in the dual has length at least a fixed positive power of $U$ up to a constant, with **no** smallness condition on $M$. Indeed in a rational subspace of dimension $i$ keep $r\cdot p$ and complete to a basis of forms with $i-1$ of the $r_j$, $j>0$. Independence of the coordinates of $p$ ensures the first form is nonzero there. The scale product is
$$
                     HE^{i-1}\ge\min(H,HE^d)\ge U^{\min(\eta,\eta e)} .
$$
For a dual vector of length at most $U$ the coefficients have polynomial size in $U$. Apply the product bound off the finite linear exceptions with a loss less than half the displayed exponent, and descend through the exceptions. This is the same proof as Lemma 2 there with the sharpened scale product.

By transference the last minimum of the primal lattice in these $n$ dimensions is $O(1/Z)$ with $Z$ a fixed positive power of $U$. The affine shift now just translates a region of bounded size. Fix a small box in the coordinates
$$
                    T/L,\qquad (x_i-p_i T-a_i)/(B L^{-\beta})
$$
near $(1,z)$ for an interior point $z$ of $A$, so the normalized errors stay in $A$. In the lattice coordinates multiply the box by $m/M$. For $l\mid m$, requiring all numerators divisible by $l$, count a translate of the sublattice of multiples of $l$. Tiling as in [the primitive count](grid.md#3-prescribing-the-patch-and-retaining-the-exact-denominator), the answer for $l\le Z$ is
$$
           HE^d\,l^{-n}\left((m/M)^n\operatorname{vol}(\text{box})
                                               +O(l/Z)\right).
$$
For $l>Z$ any translate has count
$$
    \ll\prod_{i=1}^n(1+1/(l\lambda_i))\ll HE^d/Z^n,
$$
using the successive minima $\lambda_i\ll1/Z$ of the primal lattice, Minkowski's second theorem and the basis count in that proof. As $m$ has $U^{o(1)}$ divisors, Möbius inversion gives the expected factor $J_n(m)/m^n\ge1/\zeta(n)$ with power-saving error. Thus
$$
                         H_m\gg_\eta R U^{-\eta}                   \tag{4}
$$
even with the exact denominator.

## The part of the tail with no collisions

Throughout this section fix $\delta$ as in (1), and put
$$
                   V(D)=M^{n+1}B^d D^{-e}=M(R/D)^e .
$$
With either denominator convention, the number of **pairs** $(m,x)$ in one height range $D\le T<2D$ for $U^\eta\le D\le S U^{-\eta}$ is
$$
     \operatorname{vol}(A)\, B^d\sum_m w(m)
                       \int_D^{2D} t^{-1-e}\,dt
               + O\big(V(D)U^{-c_0}\big)                            \tag{5}
$$
for fixed small $\eta>0$ and some $c_0=c_0(\eta)>0$. Apply [the uniform box count](grid.md#1-the-scale-in-every-dimension). Omitting Möbius inversion in its proof gives the unrestricted grid formula, with $m^n$ in place of $J_n(m)$. In the coordinates of that count the region is
$$
                         1\le s<2,\qquad z\in s^{-\beta}A .
$$
Approximate from both sides by a cubical mesh of size $U^{-\rho}$ with sufficiently small $\rho>0$. The sum of the box errors still saves a power. The boundary layer has volume $O(U^{-\rho})$ by the piecewise smooth boundary, so the main volume gives (5).

We also need to rule out a large mass close to or beyond $S$. The grid upper bound gives $T\ll_\eta S U^\eta$ since enlarging $B$ by a constant changes the scales by bounded factors. In coordinates at $D_*=S U^{-\eta}$ all points with $T\ge D_*$ are in a box of first side $O(U^{2\eta})$ and remaining sides bounded. Their total number is
$$
                      O_\eta(U^{2\eta} V(D_*)).                   \tag{6}
$$
Indeed in the full lattice include $m/M\in[1,2]$ and multiply the other coordinates by it. The same size bounds hold. The tiling in the large-$M$ case of the grid proof costs $O(V(D_*))$ on **each translate** of a unit box. In the small-$M$ case use $O(V(D_*)/M)$ per translate at each fixed $m$. Both follow from the last minimum bound there. No uniformity in a moving shape is needed. Choose $\eta$ so small that $(e+2)\eta<e\delta/2$. Then (6) is $O(V(L)U^{-e\delta/2})$ in (1).

Choose $0<\alpha<\min(\delta/3,e\delta/3)$. There cannot be two distinct points for the **same** $m$ in $[L,LU^\alpha]$. Otherwise $v=m(x'-x)$ is a nonzero integer vector with
$$
       |v_0|\ll ML U^\alpha,\qquad
       |v_i-p_i v_0|\ll M B L^{-\beta}\ll U^{-1/e}\quad(i>0).
$$
For the last bound use $M B R^{-\beta}= M^{-(1+\beta)/e}B^{-1/e}$. The product of the $n$ bounds is
$$
                 \ll (R/L)^e U^\alpha\le U^{-e\delta+\alpha}.
$$
The coefficients of $v$ have polynomial size. The product theorem for the independent forms $v_0,v_i-p_i v_0$ therefore forces $v$ into a finite list of proper rational subspaces. On each one apply a nonzero rational normal to $v=v_0p+O(U^{-1/e})$. Since that normal does not annihilate $p$, the entire vector tends to zero, a contradiction.

Sum (5) over full dyads from $L$ through the largest dyadic endpoint at most $L U^\alpha$. This counts distinct denominators. The remaining dyads starting below $D_*$ cost $O(V(L)U^{-e\alpha})$ in total by (5), and (6) handles the rest. Extending the main integral to infinity costs the same order as the omitted dyads. Since $\sum_m w(m)\asymp M^{n+1}$, this proves (1).

## Ranks and moments

Write
$$
      K_A=\frac{\operatorname{vol}(A)}{e}\,
                        \frac{2^{n+1}-1}{n+1} b_n .
$$
In the interval of (1) one has $M^{1/e}\ge U^{2\delta}$, so the elementary sum of the $w(m)$ in [the grid proof](grid.md#3-prescribing-the-patch-and-retaining-the-exact-denominator) gives the right hand side as $K_A V(L)(1+O(U^{-c}))$ with possibly smaller $c$. In particular when
$$
         R U^\delta\le L_j=R(K_A M/j)^{1/e}\le S U^{-\delta},
$$
one has $H_{[j]}=L_j(1+O(U^{-c'}))$. Apply (1) with $\delta/2$ just above and below $L_j$ at relative distance a sufficiently small negative power of $U$.

To include both ends put $P_j=\min\{S,R(M/j)^{1/e}\}$. For the lower bound at $P_j U^{-\delta}$, either $P_j\le R U^{2\delta}$ and (4) is within a factor $O(U^{3\delta})$ of $P_j$, or the threshold is inside (1) and the count is $\gg j U^{e\delta}$. For the upper bound at $P_j U^\delta$, if $P_j\ge S U^{-2\delta}$ the grid upper bound is within $O(U^{3\delta})$ of $P_j$. Otherwise use (1) with $\delta/2$, since $P_j\ge 2^{-1/e}R$ and $P_j=R(M/j)^{1/e}$. The count is $O(jU^{-e\delta})<j$. Letting $\delta$ be arbitrarily small proves (2). Sum its $q$th power, splitting at $M(R/S)^e\in[1,M]$. The power sum on the upper ranks is harmonic when $q=e$ and contributes at most an extra logarithm there. This proves (3).

## The actual cubic objective

Use [the fixed shifted triangle](../general/triangle.md#1-what-persists-at-rank-six) at the real cube roots $a=\sqrt[3]2$, $b=\sqrt[3]3$, now denoting the stationary shift by $u$. The objective is
$$
    f=N(P_0-1,M_0,P_1)+N(P_1,M_1,P_2)+N(P_2,M_2,P_0)-3h/4.
$$
Take $T=h$, $B=1$, $\beta=1/2$ and a fixed rational $\ell>-3/8$. Use the maximum with $f(x)\le\ell$ and $x\ge0$, under either denominator convention. Then $R=M^4$, $S=M^{14/3}$ by [the projection calculation](grid.md#4-the-cubic-threshold-at-seven-coordinates). For every fixed $0<\delta<1/2$ and $M^\delta\le j\le M^{1-\delta}$ the answer is
$$
     H_{[j]}=M^{14/3}\left(\frac{K_\ell}{j}\right)^{2/3}
                     (1+O(M^{-c})),\qquad
     K_\ell=\frac{2}{3}\,\frac{127}{7}\, b_6
               \frac{64\pi^2 ab}{405}(\ell+3/8)^{5/2}.             \tag{7}
$$
Equations (2) and (3) hold throughout. In particular the mean has exponent four and the mean square has exponent $25/3$.

Indeed every sufficiently high point of this sublevel lies in the tube
$$
                  x=Tp+u+T^{-1/2}(0,z),\qquad |z|\ll_\ell 1.
$$
On the orthant the unique zero of the leading form in projective space first gives $x/T\to p$ by compactness. In the exact expansion $f(Tp+u+y)=Tq(y)+f(u+y)$ on $y_0=0$, we have $q$ positive definite and $y=o(T)$. The cubic remainder outside a constant is absorbed in half the positive term for large $T$, giving the tube. Conversely bounded $z$ gives positive coordinates and
$$
       f(x)=q(0,z)-3/8+O(T^{-1/2}).
$$
Thus for $T\ge L$ compare with two ellipsoids $q(0,z)\le\ell+3/8\pm C L^{-1/2}$. The proof of (5) is uniform for these ellipsoids, whose volumes differ by $O(L^{-1/2})$, and all other estimates use only fixed inner and outer regions.

In the normalized coordinates of the triangle each triple contributes $\tfrac32$ times the sum of its three squared differences to $q$. Deleting the first coordinate gives a matrix of determinant $6561/16$, by [direct expansion](check_last_visit.py). The product of the five coordinate divisors is $6ab$. Hence in the original five coordinates the square root of the determinant is $27/(8ab)$. Multiplying the five-ball volume $8\pi^2/15$ by $(8ab/27)(\ell+3/8)^{5/2}$ gives the volume used in (7). The shrinking relative errors are powers of $M$ in the indicated range, so the same inversion of (1) proves (7). This computes the last sublevel visit. Equality to the level and a classical effective last height at one fixed denominator remain separate questions.
