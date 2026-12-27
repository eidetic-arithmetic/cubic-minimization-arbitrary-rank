# The three incidences on a conic exclude every exponent above two

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Polynomial quotients and their differential](fixed-quotients.md) · [Exact checks](check_conic_residues.py) · [The triangle and the surface calculation](../general/triangle.md#3-the-homogeneous-calculation-at-the-nine-marks)

## The level theorem

Use any of the shifted triangles of [Theorem 1](../general/triangle.md#1-what-persists-at-rank-six). In particular the edge weights are positive rational numbers, the two radicals generate a field of degree nine and the stationary line has no rational point. Fix a rational level $l>f(u_*)$. On any nonempty open patch of the limiting rescaled ellipsoid on this level, let $A,B$ be fixed rational polynomial readings with $|B|$ growing uniformly to infinity.

**Theorem.** For any real irrational $\alpha$ and any $\nu>2$ it is impossible to have
$$
                    |A/B-\alpha|\ll |B|^{-\nu}
$$
throughout the patch at all sufficiently large heights. In fact on some smaller open patch one has $|A/B-\alpha|\gg |B|^{-2}$ uniformly.

This is a restriction on a uniform argument at one level, even with polynomials of arbitrarily high fixed degree. It does not preclude cancellation of a common integer factor of $A,B$ at the actual point, or estimates valid only on the arithmetic subset.

By [the derivative calculation and the homogeneous pencil](fixed-quotients.md#3-the-homogeneous-pencil), a counterexample would give, on the projective cubic $Y_0=\{C=0\}$, a nonzero alternating two-form with polynomial coefficients
$$
                T=dC\wedge(V\,dU-U\,dV),
$$
where $U,V$ are homogeneous of degree $n\equiv2\pmod3$. Write $2n+1=3m+2$. The coefficients of $T$ have degree $3m+2$ and ordinary order at least $2m+1$ at each of the nine marks on $Y_0$. They satisfy
$$
                   dC\wedge T=0,\qquad \iota_X T=0                   \tag{1}
$$
on the cone, the latter by Euler's identity with $X$ the position vector. These are conditions on tensors in a **fixed six-dimensional space**, before pulling differentials back to the cubic. We will exclude every nonzero tensor with these properties, for all $m\ge0$.

This suffices also for the lower bound. Shrink the patch to make the first Laurent coefficients of $B$ and $A-\alpha B$ nonvanishing with uniform bounds as in [the local expansion](fixed-quotients.md#2-a-derivative-that-retains-the-cancellation). The second reading cannot vanish identically by rationality. If $|B(A-\alpha B)|$ tended to zero there, its leading power would give some exponent strictly above two.

## Divide by the gradient on a surface

Work over $\mathbb C$. Use the smooth general surface $S$ of the [triangle calculation](../general/triangle.md#3-the-homogeneous-calculation-at-the-nine-marks), with the target of $F$ restricted by the equation of $Y_0$. Recall that $S$ is cut out by three transformed cubics on the blowup of $\mathbb P^5$ at the marks. Write $J$ for the pullback of a hyperplane and $E$ for the sum of exceptional divisors, restricting both to $S$. Put
$$
                     L=3J-2E,\qquad D=2J-E.
$$
Here $D$ denotes a divisor, separate from the determinant coordinate of $F$. As proved there, a nonzero component of the transformed $F$ on $S$ gives a section $b$ of $L$ supported on the single secants, the double secants and the nine conics. The secants are disjoint $(-1)$-curves. Each conic is a $(-4)$-curve meeting three distinct double secants transversely, with no other incidences. Each double secant meets only that conic. The general $S$ meets the open set where $T\ne0$ by dominance of the family.

Let $W$ be the six-dimensional space of constant covectors. The gradient with one exceptional factor removed gives
$$
                  g\in W\otimes H^0(S,\mathcal O(D)).
$$
It has no common zero. Indeed the marks are the only singularities of $Y_0$ and at each one its projective quadratic part is nondegenerate. Define the rank-five bundle
$$
 0\longrightarrow\mathcal O(-D)\xrightarrow{\,g\,}
       W\otimes\mathcal O_S\longrightarrow\mathcal Q\longrightarrow0 .
$$
After dividing out its exceptional factors $T$ has values in $\bigwedge^2 W$ with twist $mL+D$. Divide by $b^m$. By (1) the result has a unique expression
$$
                             g\wedge\eta
$$
with $\eta$ a rational section of $\mathcal Q$ regular away from the secants and conics. This follows locally by taking a nonvanishing component of $g$. Moreover
$$
                             \eta(X)=0                            \tag{2}
$$
as a rational section with twist $J$, since $g(X)=0$ and $\iota_X T=0$. Evaluation on $X$ is a bundle map on the whole surface, including the exceptional curves.

We show that $\eta$ has no poles. Let $R$ be its effective pole divisor, so that $\eta$ as a section of $\mathcal Q(R)$ is nonzero generically on every component of $R$. This uses smoothness to extend across isolated points. On every secant the line of $g$ is constant by $D\cdot{\rm secant}=0$. Thus $\mathcal Q$ restricts to a trivial bundle. A single secant of positive pole order $a$ would have $\deg R|_{\rm secant}=-a$, impossible. For a conic $B_0$ write $c$ for its pole order and $a_i$ for those of the three incident lines. By restriction to each line we have $a_i\le c$.

## The three incidences

By diagonal congruence by cube roots of unity we may take the plane of $B_0$ to have equations
$$
                 \ell_i=P_i+M_i+P_{i+1}=0 \quad(i\bmod3).
$$
On the conic $\sum P_iP_{i+1}=0$. The $dN_i$ on its plane are $3(P_i^2+P_iP_{i+1}+P_{i+1}^2)d\ell_i$. On the conic this quadratic coefficient factors, apart from 3, as
$$
                  (P_i+P_{i+1})(P_0+P_1+P_2).
$$
The common last factor cuts the two marks and disappears on the blowup. Parameterize the conic by
$$
             (P_0,P_1,P_2)=(s(s+t),t(s+t),-st).
$$
In the basis $k_i d\ell_i$ of a three-space $W_0\subset W$ the line of $g$ is now given by
$$
                         ((s+t)^2,t^2,s^2).                       \tag{3}
$$
In particular identify $W_0$ with $\operatorname{Sym}^2 Z$ for a two-dimensional space $Z$ by taking these three squared linear functionals as coordinates. The line is $\langle r^2\rangle$ at $r=(s,t)$. Contracting one index with $\det(r,-)$ identifies the quotient of $W_0$ by this line with $Z\otimes\mathcal O_{\mathbb P^1}(1)$, since the contraction is surjective with precisely that kernel. Thus
$$
             \mathcal Q|_{B_0}\simeq
             (Z\otimes\mathcal O(1))\oplus\mathcal O^3 .
$$
If $c>0$ then $R\cdot B_0=-4c+\sum a_i\le-c$. A nonzero restriction is possible only for **$c=a_0=a_1=a_2=1$**. It then corresponds to a single nonzero vector $z\in Z$, and takes values in $W_0/\langle g\rangle$ after twisting.

At a vertex of the conic with $P_i=P_{i+1}=0$ the incident double secant lies in the two hyperplanes $\ell_j=0$ for $j\ne i$, since these are the only vanishing factors on their respective edges at the vertex. It does not lie in $\ell_i=0$. Otherwise it would be a line in the original plane through the vertex cut out by the determinant, whose only line there is $P_0+P_1+P_2=0$. Along this secant the twist by $R$ has degree zero. The value of the twisted section is therefore a **constant class** modulo the constant gradient line. By (2) that class annihilates every point of the secant. At the intersection it is in $W_0/\langle g\rangle$, so its $i$th coordinate must be zero. This coordinate is well defined since the $i$th coordinate of (3) vanishes there.

Let $r_i$ be the corresponding parameter. The coordinate in question on $\operatorname{Sym}^2 Z$ is proportional to contraction twice with $\det(r_i,-)$, by (3). We have already contracted once to obtain $z$ up to scale. Thus $\det(r_i,z)=0$. Even two of the three distinct parameters force $z=0$. This contradiction excludes a pole on every conic, and hence also on every secant.

## The last constant covector

The divisor $D$ is base point free by the gradient. It is big since
$$
         D^2|_S=(2J-E)^2(3J-2E)^3=108-72=36
$$
by intersection on the blowup of $\mathbb P^5$. Kawamata–Viehweg vanishing for $K_S+D$ and Serre duality on the smooth projective surface give $H^1(S,\mathcal O(-D))=0$. The defining sequence for $\mathcal Q$ now lifts the regular $\eta$ to a **constant** covector in $W$. By (2) it annihilates $S$. This surface spans the whole projective space, since its secants contain all nine marks after projection, and their six coordinates are distinct characters on the nine-element group. The lift is zero. This contradicts $T\ne0$ and proves the theorem. $\square$
