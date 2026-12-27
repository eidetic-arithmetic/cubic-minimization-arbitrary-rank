# How accurately can a polynomial quotient recover one cube root?

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The shifted rank-six triangle](../general/triangle.md#1-what-persists-at-rank-six) · [The two cubic residuals](residue.md#2-the-fixed-example)

[The three conic incidences](conic-residues.md#the-level-theorem) complete this calculation. They exclude the last possible degree class below and give exponent two for every irrational target even on a single level.

## 1. An obstruction to reducing to one irrationality measure

Let $f$ be as in [Theorem 1 of the triangle calculation](../general/triangle.md#1-what-persists-at-rank-six). The normalized leading cubic is a positive rational combination of the three edge norms. The stationary line contains no rational point. Fix a rational level $l$ above contact, and use a nonempty open patch of the limiting ellipsoid at this end. Write $H=\sqrt t$ on
$$
                 X=tp+u_*+H^{-1}Y,\qquad f(X)=l .
$$
In particular one can use $a=\sqrt[3]2$, $b=\sqrt[3]3$, the normalized offsets $(0,-5,-4,-1,-2,-3)/6$ in the order $(1,a,a^2,b,b^2,ab)$ and the level $1/4$.

Take rational polynomials $A,B$ in the six original coordinates, with $B$ nonzero on the level, and real irrational $\alpha$. Suppose that on the patch
$$
                  |B|\asymp H^m,\qquad
            |A/B-\alpha|\ll H^{-\mu},\qquad \mu>2m.                  \tag{1}
$$
An open patch may always be shrunk to get the two-sided bound for the actual top growth of $B$.

**Theorem 1.** In (1), $\alpha\in\mathbb Q(a,b)$, $m$ is a positive integer, $m\equiv1\pmod 3$, and $\mu\le 2m+1$. The least degrees of $A,B$ modulo $f-l$ are equal and congruent to two modulo three. If $\alpha$ is cubic then $m\ge4$. Consequently on any such patch
$$
       |A/B-\alpha|\ll |B|^{-\nu},\qquad \nu>9/4,
$$
is impossible for a cubic irrational $\alpha$ and a growing $B$. On the full real tube of any fixed positive radius the corresponding obstruction holds for **every** irrational $\alpha$ and **every** $\nu>2$.

The point is that $A,B$ could have arbitrarily large degrees. For example an attempt to exclude late integer points using an irrationality measure with exponent $5/2$ for one cube root would need to improve on $5/2$ in the approximation. No two fixed rational polynomial readings give that improvement uniformly over the patch. This still leaves cancellation of a large common divisor found only at the integer point. A fixed rational grid would permit clearing a fixed denominator in $A,B$.

## 2. A derivative that retains the cancellation

For a nonzero polynomial on the level, its growth exponent $w$ on the patch is an integer. Indeed in $r=H^{-1}$ the equation becomes $q(Y)+f(u_*+rY)=l$ for a positive definite quadratic form $q$ on the chosen transversal. Eliminate one coordinate on a regular chart. The resulting Laurent series of the polynomial has a first term with coefficient function not identically zero. Otherwise the polynomial vanishes on a relatively open subset of the absolutely irreducible level. On a smaller compact patch the series and its derivatives have the corresponding uniform bounds. This also proves additivity of $w$ on products. The [bounded polynomial theorem](../general/triangle.md#5-why-only-the-cost-remains) says that a rational polynomial with $w\le0$ is constant on the level.

In (1), $A$ and $B$ cannot both be constant. Since $A/B$ tends to a nonzero number when $m\ge0$ and $A$ is bounded if $m=0$, that case is impossible. Also $m<0$ is impossible for a nonzero rational $B$. Write $w(A-\alpha B)=-s$, so $s\ge\mu-m>m$. The difference does not vanish identically since $A,B$ are rational and $\alpha$ is irrational.

Let $d$ denote the exterior derivative, and in the original coordinates form the rational two-form
$$
            J=df\wedge(B\,dA-A\,dB).
$$
Its coefficients are well defined modulo $f-l$. For any coordinate pair the tangent derivation $f_i\partial_j-f_j\partial_i$, where $f_i=\partial_i f$, increases growth exponent by at most two. To see this, $df=O(H)$ since the coefficient of $t$ in the gradient at $tp+u_*$ vanishes by stationarity. Take $t$ equal to the first coordinate, translating the choice of $u_*$ along $p$ if needed. A motion of speed $O(H)$ in the original entries gives speed $O(1)$ in $H$ and $O(H^2)$ in the free $Y$ coordinates. The Laurent expansions give the asserted derivative estimate. Substituting $A-\alpha B$ for $A$ in $J$ now bounds its coefficients by
$$
                           O(H^{m-s+2}).
$$

If $s\ge m+2$ all coefficients are constant on the level. In that case $df\wedge J=0$ forces $J=0$. In fact $H^{-1}df$ has limiting values spanning the five-dimensional space annihilating $p$, by the positive transverse Hessian and the open ellipsoid patch. A nonzero two-form cannot wedge to zero with three independent covectors. But $J=0$ gives $d(A/B)=0$ on the level and makes the quotient constant, a contradiction. Hence $s=m+1$, and every coefficient of $J$ has growth at most one.

## 3. The homogeneous pencil

We use the following consequence of [Lemma 3 and its generic surface](../general/triangle.md#3-the-homogeneous-calculation-at-the-nine-marks). Write $C$ for the leading cubic, $Y_0=\{C=0\}\subset\mathbb P^5$ and $F=(N_0,N_1,N_2,D)$ for the three norms and the determinant in normalized coordinates. For a homogeneous section of degree $n>0$ on $Y_0$ with ordinary order at least $\lceil2n/3\rceil$ at the nine marks, either the section is zero or $3\mid n$ and it is a polynomial in $F$ of degree $n/3$. In particular, order **strictly** larger than $2n/3$ at every mark forces zero. Indeed in the equality case divide out the order $2n/3$ at each exceptional divisor on the blowup. On a general surface $S$ given by $[F]=[t_0]$ the remaining divisor is supported on the secants and conics. An extra exceptional curve is impossible. Each exceptional divisor meets $S$ in a curve, as three quadrics on $\mathbb P^4$ have common zero set of dimension at least one.

For a polynomial of degree $n$ whose growth exponent is at most $w$, the ordinary order of its top part at the physical mark on $Y_0$ is at least
$$
                            \left\lceil(2n-w)/3\right\rceil.         \tag{2}
$$
This is the [local weighted calculation in the triangle proof](../general/triangle.md#4-matching-one-lower-degree-at-both-ends-of-a-secant). Homogenize in $s_0$ and write the local point as $p+s_0 u_*+z$. The weights of $s_0,z$ are two and three. The growth estimate gives weighted order at least $2n-w$ modulo the local equation, since the first term must vanish on the limiting quadric until this order is reached. Setting $s_0=0$ gives (2). The calculation transports to every mark by conjugating the coefficients and $\alpha$ together. The nine marks occur since the two independent cube classes give all nine embeddings of $\mathbb Q(a,b)$.

Choose least-degree representatives, let $n$ be the larger degree, and let $U,V$ be the respective degree-$n$ parts on $Y_0$. The section $U-\alpha V$ has order at least
$$
             k=\left\lceil(2n+m+1)/3\right\rceil
$$
at the physical mark. This vanishing is a system of linear equations over $\mathbb Q(a,b)$ in the original coordinates. If $\alpha$ were outside that field the same bound would hold separately for $U,V$ and hence at all nine marks, contradicting $k>2n/3$. Similarly if $U,V$ were dependent, $U-\alpha V$ would be a nonzero scalar multiple of one rational section, giving the same contradiction. Thus the degrees coincide and $U,V$ are independent. Here rationality always refers to the original coordinates.

The leading two-form
$$
                   J_0=dC\wedge (V\,dU-U\,dV)
$$
has degree $2n+1$ in its coefficients and is nonzero modulo $C$. Otherwise $U/V$ would be constant on the smooth locus of the irreducible cone. In particular some coefficient still has degree $2n+1$ after reduction. Since each coefficient of $J$ has growth at most one, (2) gives order at least $\lceil(4n+1)/3\rceil$ for every coefficient of $J_0$ at every mark.

If $2n+1\equiv1\pmod3$, this exceeds $2(2n+1)/3$, which is impossible. If $2n+1\equiv0\pmod3$, all coefficients of $J_0$ are polynomials in $F$ of the same degree. On a general $S$ the nonzero two-form therefore has a fixed projective value. From $dC\wedge J_0=0$ all gradients $dC$ on $S$ must lie in a common space of dimension at most two. The assertion extends to the base curves by density. Yet at the sums of the identity mark and the marks with
$$
             (w_1,w_2)=(\omega,\omega),(1,\omega),(\omega,1),
               \qquad \omega^2+\omega+1=0 ,
$$
the three gradients have independent midpoint parts. Up to the common factor $9\omega$ they are
$$
             (k_0,0,k_2),\quad(0,k_1,k_2),\quad(k_0,k_1,0),
$$
where $k_i$ are the positive edge weights of $C$. These sums lie on three secants in every $S$, and the rows follow by differentiating the three edge norms.

Only $n\equiv2\pmod3$ remains. Put $j=\lceil(2n-m)/3\rceil$. At the physical mark $V$ has order at least $j$ and $U-\alpha V$ has order at least $k$. Thus every coefficient of $J_0$ has order at least $k+j$ there, since $dC$ vanishes at the mark. For this differentiation one may remove local multiples of $C$ from $U-\alpha V$ and $V$ first. Their extra gradients disappear after wedging with $dC$ modulo $C$. Equivalently work in an affine chart, where the radial part of $V\,dU-U\,dV$ vanishes by homogeneity. The same bound holds at all marks. Now $(4n+1)/3$ is integral, and
$$
                  k+j\ge(4n+1)/3 .
$$
Strict inequality gives order greater than $2(2n+1)/3$, again impossible. Equality requires both ceiling arguments integral, giving $m\equiv1\pmod 3$.

If $\alpha$ is cubic and $m=1$, the product of $A-\alpha' B$ over its three conjugates has growth at most $-2+1+1=0$. By [Theorem 1 on the level](../general/triangle.md#1-what-persists-at-rank-six) each factor is constant there. This contradicts the growth of $B$. Hence $m\ge4$, and $\mu/m\le2+1/m\le9/4$.

## 4. The full tube

If (1) holds throughout an open transverse patch without a level restriction, each ordinary coordinate derivative costs at most one power of $H$. Hence the rational coefficients of $B\,dA-A\,dB$ are bounded and are polynomials in $f$ by the full-tube theorem. A bound on an open ball works here since each coefficient of a power of $H$ is polynomial in $Y$. The estimate improves to $O(H^{m-s-2})$ upon contraction with the **fixed** vector $p$, because the derivative $\partial_p$ at fixed unscaled transverse displacement lowers the exponent by two. Therefore the contraction tends to zero. As $f$ ranges over an interval of limiting values on the patch, the resulting polynomial in $f$ is identically zero. The coordinates of $p$ are rationally independent, so every coefficient polynomial vanishes. This makes $A/B$ constant and proves the claim.

The obstruction concerns uniform estimates for fixed rational readings. It gives no bound for one integer visit to the shifted end. In particular it leaves the [height-dependent divisibilities of the two edges](residue.md#2-the-fixed-example) available.
