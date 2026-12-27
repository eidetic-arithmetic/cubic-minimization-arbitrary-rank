# One interval for every grid and a transition with no limiting exponent

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Last visits on variable grids](grid.md#1-the-scale-in-every-dimension) · [Fixed-grid intervals](phase-intervals.md#the-two-possible-lengths)

## The right endpoint

Let $p=(1,p')$ have $n$ real algebraic coordinates independent over $\mathbb Q$, $a=(0,a')$ be algebraic and $\beta>1/(n-1)$. Use powers $L=M^\ell$, $B=M^\gamma$ for fixed $\ell>0$, $\gamma\ge0$ and positive integers $M\to\infty$. One integer row $r=(r_0,r')$ must certify absence of points of $m^{-1}\mathbb Z^n$ in
$$
        x_0=t,\qquad |x_i-p_it-a_i|\le B t^{-\beta}\quad(i>0)
$$
simultaneously for every integer $M\le m\le2M$ and all real $L\le t\le X$. The certificate required is
$$
    \operatorname{dist}\big(t\,r\cdot p+r\cdot a,m^{-1}\mathbb Z\big)
                         > B t^{-\beta}\|r'\|_1.                      \tag{1}
$$
The integer gap can depend on $m$. Let $X_M$ be the supremum of such endpoints, including $L$ by convention.

As in the [grid theorem](grid.md#finding-the-projection-and-proving-the-upper-bound), set
$$
 d=\max_{\lambda\in\mathbb R}\dim_{\mathbb Q}\{r\in\mathbb Q^n:r\cdot(a-\lambda p)\in\mathbb Q\},
                      \qquad h=n-d .
$$
Thus $1\le d\le n$. Put
$$
 z=\beta\ell-1-\gamma,\qquad
 F=(n-1)z-2,\qquad G=\frac{(d-1)(z+\ell)-1}{d}.
$$
**Theorem 1.** Except at $hz=1$ the exponent of the best endpoint is
$$
 \lim_{M\to\infty}\log_M X_M=
 \begin{cases}
   \max(\ell,F)& hz>1,\\
   \max(\ell,G)& hz<1 .
 \end{cases}                                                        \tag{2}
$$
At $hz=1$ the lower limit is at least $\max(\ell,G)$ and the upper limit at most $\max(\ell,F)$. Both bounds can be attained by **the same fixed input**. In particular at cubic width $\beta=1/2$ a single example has lower limit $29/7$ and upper limit $5$.

In particular, at **every** fixed positive power above the last-visit scale in the grid theorem, a single row excludes an interval extending a further positive power, across the entire block of grids. Indeed
$$
    F-\ell=d(G-\ell)+hz-1 .
$$
The two tests $F>\ell$ and $G>\ell$ are precisely that $L$ be above the full scale or above the projected scale, respectively, by a power. The second requires $(d-1)z>1+\ell$. If it matters when $hz\le1$, then $d>(n+1)/2$, so the [computable large graph](grid.md#finding-the-projection-and-proving-the-upper-bound) suffices. A smaller graph cannot change the answer in (2). The estimates with fixed rational power losses and rational parameters are effective by [OpenAI's Theorem A through linear exceptions](../general/diagonal.md#1-a-uniform-statement-for-arbitrary-scales). Classical Schmidt suffices for the exponents.

## Clearing a Farey gap

Take $X=M^x$ with fixed $x>\ell$. The union of all forbidden rational centers in (1) is exactly the set of fractions with reduced denominator at most $2M$. Indeed every positive integer at most $2M$ has a multiple in $[M,2M]$. Thus the row value stays in a single gap of the Farey sequence of order $2M$, extended periodically. Write the endpoint of smaller denominator as $k/q$ and the other denominator as $q_*$. Consecutive fractions have gap $1/(q q_*)$ and $q+q_*>2M$, so $q_*>M$.

Multiply the original row by $q$ and now call the result $r$. Write $s=r\cdot p$, $c=r\cdot a-k$, $w=\|r'\|_1$. The distance to **each** endpoint exceeds the row error. Hence
$$
 B w t^{-\beta}< |ts+c| < 1/q_* - B w t^{-\beta}
                 \quad (L\le t\le X).
                                                                    \tag{3}
$$
In particular
$$
   1\le w\ll M^z,\qquad |s|\ll M^{-1-x},\qquad |c|\ll M^{-1}.         \tag{4}
$$
Indeed subtract the endpoint values at $L,X$ and use $X/L\to\infty$. If $w=0$ the small integral slope is zero and no test works. All coordinates of $(r,k)$ are $O(M^z)$. Conversely, if (3) holds for any integer $(r,k)$ with $q_*$ replaced by $2M$, the gap on either side of the integer $k$ suffices for (1).

## Two obstructions

Assume $z>0$, since (4) and independence already exclude $z\le0$ for large $M$. In a fixed rational subspace of the $(r,k)$-space on which $s,c$ are independent, keep both and complete to independent forms by transverse coordinates $r_i$ for $i>0$. By (4) the product has size at most a constant times
$$
                      M^{-2-x+(n-1)z}=M^{F-x}.
$$
If $x>F$, the Subspace Theorem confines all such vectors to finitely many proper subspaces. As throughout, their ordinary heights are polynomial in $M$, and we choose a smaller product loss than the given power saving and descend through the exceptions. A rational space with $s$ identically zero has $r=0$. Otherwise dependence means that we have reached a fixed rational graph $c=\lambda s$, of dimension $j\le d$.

On such a graph the lower inequality in (3) at $L$ gives
$$
                       w\ll M^{z+\ell-x}.
$$
The remaining coordinates are bounded by a fixed multiple of $w$. The algebraic form $s$ is nonzero on every nonzero rational vector of the graph. The [one-form bound](phase-intervals.md#why-mixing-the-lengths-cannot-save-rows) in dimension $j$ gives $|s|\gg_\epsilon w^{-(j-1)-\epsilon}$. Thus along any unbounded sequence
$$
               1+x\le (j-1)(z+\ell-x),\qquad x\le G.                  \tag{5}
$$
This shows $x\le\max(F,G)$ whenever endpoints of exponent $x>\ell$ exist for arbitrarily large $M$. For $hz\ge1$ the identity following (2) gives the desired upper bound.

For $hz<1$ take any dimension-$d$ graph and consider $J=c-\lambda s$. On the rational quotient by this graph, of dimension $h+1$, the form $J$ has no nonzero rational zero. Use the lattice quotient by the saturated integer graph. If $J\ne0$, (4) and the same one-form bound give
$$
                       M^{-1}\gg |J|\gg_\epsilon M^{-z(h+\epsilon)},
$$
which is impossible. Hence (5) applies even if $x\le F$. This proves the upper bounds. For effectivity one only needs to find the large graph when the two-form argument alone does not suffice. If $F>\ell$ and $hz\le1$, then $(n-1)z>2+\ell$ forces $d>(n+1)/2$.

## Building the rows

First suppose $x<G$ and $x>\ell$. In a fixed integer basis of a dimension-$d$ graph the coefficients of $s$ are independent real algebraic numbers, and $d\ge2$. There is a row on this graph with
$$
               s\sim 1/(8MX),\qquad w=o(M^{z+\ell-x}).
$$
Indeed $(1+x)/(d-1)<z+\ell-x$. Normalize the first coefficient to one and use [phase steering](phase-intervals.md#steering-all-the-phases) with no phase coordinates, scale $MX$ and any sufficiently small positive slack in the coefficient exponent. The first basis coefficient is also controlled by the bounded slope and the other coefficients. Now $ts+c=(t+\lambda)s$ exceeds the error already at $L$ and is below $1/(4M)$ through $X$. This gives the converse of (3).

Now suppose $hz>1$ and $\ell<x<F$. We claim that the lattice
$$
       \big(Mc,\ MXs,\ M^{-z}r'\big),\qquad(r,k)\in\mathbb Z^{n+1},
$$
has covering radius tending to zero by a power. Its dual, up to a choice of signs, has vectors
$$
       (m/M,\ t/(MX),\ M^z E),\qquad E=y-tp'-ma',
             \quad (m,t,y)\in\mathbb Z^{n+1}.
$$
We exclude all nonzero dual vectors of norm at most $M^\rho$ for some small $\rho>0$. On a rational space of dimension $j$ take the maximum number of independent error forms. The following bounds on the products of a completed system omit a common factor $M^{j\rho}$.

* If the space contains $(0,p)$, it contains the entire $m=0$ space by rational independence. Keep all errors and $t$, adding $m$ if necessary. The product is bounded by $M^{2+x-(n-1)z}$.
* Otherwise the errors have rank $j$ or $j-1$, because adjoining $m$ suffices. In the first case the product is bounded by $M^{-jz}$. In the second, the space contains $(1,\lambda,a'+\lambda p')$ for some $\lambda$. Its $n+1-j$ independent rational normals give independent solutions of $r\cdot(a+\lambda p)\in\mathbb Q$ after dropping their first coordinates. Hence $j-1\ge h$. Completing by $m$ gives product at most $M^{1-(j-1)z}\le M^{1-hz}$.

Choose $\rho$ small enough to retain all three savings. Polynomial height and descent through rational exceptions exclude every such vector. Transference proves the claim. Approximate $(1/8,1/8,0)$ by a lattice vector. Then $c\sim1/(8M)$, $s\sim1/(8MX)$, and $BwL^{-\beta}=o(1/M)$, which gives (1) for all grids. This proves Theorem 1 apart from the example.

## A sharp oscillation at the transition

Use $n=8$, $\beta=1/2$, $B=1$, $L=M^4$, any independent algebraic $p$ as above and
$$
                            a=(0,\ldots,0,\alpha)
$$
for a real algebraic irrational $\alpha$. The graph for $\lambda=0$ has dimension seven. There is no full graph, since the first coordinate would give rational $\lambda$ and the second would force $\lambda=0$. Thus $d=7$, $h=z=1$, $G=29/7$, $F=5$.

**Theorem 2.** Write $D_\alpha=\liminf_{b\to\infty} b\,\operatorname{dist}(b\alpha,\mathbb Z)$ for positive integers $b$. Always
$$
                    \liminf_M\log_M X_M=29/7 .
$$
The upper limit is $5$ if $D_\alpha<1/16$, and $29/7$ if $D_\alpha>1/16$. In particular $\alpha=\sqrt{101}$ gives both distinct limits and $\alpha=\sqrt2$ gives convergence to $29/7$.

**Necessity.** Suppose $x>29/7$ can be reached along a sequence. In (3) take $b=r_7$ so $c=b\alpha-k$. By (5) we must have $c\ne0$ eventually. The original transverse norm before multiplication by $q$ tends to infinity. Indeed its slope tends to zero and no bounded nonzero integer row can do this. Since $w=O(M)$, it follows that $q=o(M)$ and $q_*=(2+o(1))M$. Also $M L |s|\to0$. Putting $u=M|c|$, (3) at $L$ gives
$$
  0< |b|/M\le w/M\le\min(u,1/2-u)+o(1).
$$
Here $|b|\to\infty$ since $0<|c|=O(1/M)$. Consequently
$$
                  |b|\,|b\alpha-k|\le u(1/2-u)+o(1)\le 1/16+o(1).
                                                                    \tag{6}
$$
This excludes every $x>29/7$ for $D_\alpha>1/16$.

For any irrational $\alpha$, let $P/Q$ run through its continued fraction convergents and set $M=2Q$. The same inequalities imply $0<|b|\le(1/2+o(1))Q$, $|b\alpha-k|\le(1/4+o(1))/Q$. Since $|Q\alpha-P|<1/Q$,
$$
   |bP-kQ|\le |b||Q\alpha-P|+Q|b\alpha-k|\le 3/4+o(1).
$$
This forces $Q\mid b$, impossible. Together with the graph construction this proves the lower limit.

**Sufficiency.** Suppose $b|b\alpha-k|<1/16-\delta$ infinitely often with $b\to\infty$ and $\delta>0$. Take $M$ nearest to $1/(4|b\alpha-k|)$. Then $M|b\alpha-k|=1/4+o(1)$ and $b/M\le 1/4-4\delta+o(1)$. Fix $4<x<5$ and set $r_7=b$. We can choose integer $r_0,\ldots,r_6$ so that
$$
        \left|\sum_{i=0}^6 r_i p_i + b p_7\right|=o(1/(MX)),
                          \qquad \sum_{i=1}^6|r_i|=o(M).
$$
Indeed the lattice with first coordinate $MX\sum_{i=0}^6 r_i p_i$ and other coordinates $r_i/M$ has covering radius $o(1)$ since $1+x<6$. This is the no-phase lattice in the [steering proof](phase-intervals.md#steering-all-the-phases), now with no exact dual relations. Its covering bound is uniform even for the unbounded target $(-MX b p_7,0,\ldots,0)$. Therefore $M|ts+c|=1/4+o(1)$ throughout the interval and $MBwL^{-\beta}=w/M$ stays strictly below $1/4$ by a fixed margin. The converse of (3) applies. Letting $x$ tend to five proves the upper limit.

For $\alpha=\sqrt{101}$ the powers of $10+\sqrt{101}$ give $|k^2-101b^2|=1$, so $b|b\alpha-k|\to 1/(2\sqrt{101})<1/16$. For $\alpha=\sqrt2$, $|k^2-2b^2|\ge1$ gives $D_\alpha\ge1/(2\sqrt2)>1/16$. Both use the same direction, for example $p_i=2^{i/8}$. The equality case $D_\alpha=1/16$ is left open here.

The oscillation concerns the cost of excluding a whole **interval** with **one** row. The last-visit exponent of the underlying grids still exists by the [grid theorem](grid.md#1-the-scale-in-every-dimension).

## Two explicit blocks

Take $p_i=2^{i/8}$, $\alpha=\sqrt{101}$ as above and write $P+Q\sqrt{101}=(10+\sqrt{101})^{24}$. For the **same interval rule** $[M^4,M^{9/2}]$ the two answers are

| First denominator $M$ | One row for the entire block |
|---|---|
| $2Q=1772228437442398060646417376480$ | Impossible |
| $(P+1)/2=4452668842127381259040196654401$ | [Explicit row](check_grid_intervals.py) |

These finite statements use only elementary bounds. At the larger $M$ the displayed row in the script has last entry $Q$. The [integer checks](check_grid_intervals.py) by repeated square roots give
$$
   w/M<0.212,\quad M^{11/2}|s|<0.001,\quad
                  0.249<M|Q\sqrt{101}-P|<0.251 .
$$
Apply the converse of (3) with $k=P$. To find the row, reduce the first seven coordinates with a heavy weight on their scalar product with $p$, then round the coordinates of a target canceling $Qp_7$ in that basis. The replay needs only the eight resulting coefficients.

At $M=2Q$ suppose there were a row. After Farey clearing, $|s|<2M^{-11/2}$ and $w<M$. Every integer row with transverse norm $v\ge1$ and slope of absolute value below one has absolute slope at least $(4v+1)^{-7}$. Its slope is a nonzero algebraic integer by Eisenstein at two, and the seven other conjugates have absolute values at most $4v+1$. Applying this to the original row gives $q<M/10$, since otherwise its transverse norm is at most 10. Thus $q_*>19M/10$.

At the left endpoint (3) gives $w/M<5/19$ and $Q|c|<5/19+1/\sqrt M$. Write $b=r_7$. As $|Q\sqrt{101}-P|<1/Q$,
$$
       |bP-kQ|<10/19+5/19+1/\sqrt M<1 .
$$
Since $P^2-101Q^2=1$ and $|b|<10Q/19$, this forces $b=k=0$. Now (3) gives $w/M<M L|s|<2/\sqrt M$. The norm bound yields $|s| >(10\sqrt M)^{-7}$, contradicting $|s|<2M^{-11/2}$. All numerical inequalities used here hold for $M>10^6$.
