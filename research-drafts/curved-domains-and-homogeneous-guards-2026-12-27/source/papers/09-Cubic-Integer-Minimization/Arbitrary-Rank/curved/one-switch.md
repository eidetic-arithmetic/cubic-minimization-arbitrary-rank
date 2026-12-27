# Two positive definite quadratic bounds with a difference of rank one

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [Common quadratic part](parallel.md#two-reductions-with-a-face-count) · [One squared coordinate](one-square.md#the-one-square-theorem) · [Two squared coordinates](../../../10-Signed-Cubic-Equations/gram/two-guard.md#the-result) · [Checks](check_one_switch.py)

## The sharp distinction

Consider the integer points of
$$
               H\ge S_1(z),\qquad H\ge S_2(z),                         \tag{1}
$$
where $S_i$ are rational quadratic polynomials with positive definite quadratic parts $A_i$. The base $z$ ranges over the full lattice, with no side constraints. The recession cone is a single ray. Allow arbitrary dimension and any rational objective of degree at most three.

**Theorem.** If $\operatorname{rank}(A_1-A_2)\le1$, exact minimization is decidable. The algorithm gives a minimizing point or a polynomial path of feasible lattice points with values tending to minus infinity. At rank two, unboundedness below is c.e.-complete on a fixed family, even with $A_1-A_2$ positive semidefinite and with all objectives differing only in one linear square. In fact on this family the image is $\mathbf Z$ or $\mathbf Z_{\ge0}$, and in the second case the objective is coercive with a unique minimum. In both cases it grows to positive infinity on every infinite feasible straight ray.

Here polynomial paths are parametrized by sufficiently large positive integers. One may pass to progressions. The c.e. assertion concerns the specified family, where a single negative value certifies unboundedness.

Replacing $H$ by the larger of the two quadratics can give a separate **quartic** on each side of a parabola. When a direction of the quartic kernel crosses that parabola, the cubic term need not vanish on the kernel. We will interpolate the two bounds until a square first disappears from the quartic. The two signs of a linear coordinate then bound the residual cubic between two quadratic forms times that coordinate.

## Reductions on a lattice

Pass to finitely many progressions to round both bounds up exactly, as in [moving to the bottom](parallel.md#moving-to-the-bottom). We keep the notation for the resulting integral endpoints. The rank-zero case follows from the [parallel reduction](parallel.md#cutting-the-common-quartic-down-to-cubics) and the [half-space algorithm](one-square.md#rounding-the-longest-coordinates-first). In rank one, exchange the bounds if needed and write
$$
 S_1=S=A+\text{affine},\qquad S_2=S-\lambda x^2+t,\qquad
                    A-\lambda x^2\succ0.                             \tag{2}
$$
Here $\lambda>0$ is rational, $x$ a nonzero rational linear form and $t$ rational affine. Set $s=\max(S_1,S_2)$. For any rational affine coordinate changes below, the resulting full lattice coset is a finite union of products of rational arithmetic progressions. Indeed clear denominators and use a multiple of the standard lattice contained in the resulting lattice. All bounded readings are on known rational grids. In particular a bounded interval for $t-\lambda x^2$ gives only finitely many values.

We use two elementary consequences of the [one-parameter lemma](one-square.md#a-quadratic-family-in-one-integer-parameter).

1. A quadratic can be minimized on either $t\ge\lambda x^2$ or $t\le\lambda x^2$. The same holds at $t-\lambda x^2=h$ for fixed rational $h$. Here $x,t$ may be affine after restriction.
2. On $t-\lambda x^2=h$ with $x,t$ independent coordinates, one can also minimize a polynomial which is at most quadratic in all the **other** coordinates jointly, with arbitrary polynomial coefficients in $x,t$.

For the second statement substitute $t=\lambda x^2+h$. Its progression restriction becomes a residue test on $x$ by clearing denominators. Apply the lemma in $x$ on both tails. For the first statement, if the two linear parts together have rank at most one, the domain is a finite union of intervals and points in a single parameter, and the lemma applies directly. Rank zero needs only ordinary quadratic minimization.

Otherwise use independent coordinates $x,t$ and the remaining coordinates $u$. Equality was just handled. On each side the quadratic matrix on $u$ is constant. A negative direction or a nonzero affine tilt on its kernel gives a line of escape in a fixed fibre, since the half-parabola region on each product grid is Zariski dense in $x,t$. Split off the kernel by a lattice basis. On the positive definite part the real center is rational affine in $x,t$, so the best integral offsets from that center are constant on finer progressions, by a fixed ellipsoid search. It remains to minimize a quadratic in $x,t$ on a half-line in $t$ for each $x$. Its endpoint after rounding is quadratic on progressions. For a positive coefficient of $t^2$ also try the two grid neighbors of the affine vertex where feasible. A negative coefficient gives escape, and a zero coefficient only requires the sign test on the slope. The remaining tests and objectives are univariate polynomials on progressions. All these procedures detect empty pieces and give polynomial paths in unbounded cases.

By [vertical minimization](parallel.md#moving-to-the-bottom) we need only handle the endpoint $H=s$ for
$$
              f=bH^2+q(z)H+c(z),\qquad b\ge0,\qquad
                          D=bA+q_2\succeq0,                          \tag{3}
$$
plus finitely many separately solved fibres. The subscripts denote homogeneous parts. For $b=0$ we may assume $q\ge0$ on the whole grid, by the vertical escape test. All estimates below are effective. One can choose constants by coefficient bounds and positive definite lower bounds, or find the resulting cutoffs by real quantifier elimination. Compare the endpoint to any one feasible endpoint value $B$. It suffices to cover the sublevel $f(s,z)\le B$ by finitely many sets on which the optimization has been solved. Each set may include additional feasible points.

## When the cubic in the kernel vanishes

Put $K=\ker D$ and split $z$ into coordinates $u$ along $K$ and $v$ transverse to it. With $\ell=bS+q-D$ affine, $C=S\ell+c$ cubic or lower and $h=(t-\lambda x^2)_+$, we have
$$
            f(s,z)=S D+C+h[bS+D+\ell+bh].                           \tag{4}
$$
Here $r_+=\max(0,r)$. For $b>0$ the bracket is at least a positive constant times $N^2$ at all sufficiently large $N=1+\|z\|$. For $b=0$ it equals the nonnegative slope $q$.

If $C_3$ vanishes on $K$, then $|C|\ll(1+\|v\|)N^2$, since each cubic monomial contains a transverse coordinate. As $S D\gg N^2\|v\|^2$ for large $N$, the sublevel bounds $v$. Fix each such $v$. The expression $S D+C$ is now quadratic on $u$. For $b=0$, $q$ is constant on this slice since its linear part must vanish on the kernel by nonnegativity. Thus both branches are quadratic and the first elementary consequence applies. For $b>0$, the sublevel and the bracket bound give $h=O(1)$, outside a bounded ball. At $h=0$ optimize the quadratic on $t\le\lambda x^2$. At each positive fixed $h$ optimize the quadratic on $t-\lambda x^2=h$. Include the finite ball directly.

If $C_3$ is nonzero on $K$, a rational direction in $K$ with negative cubic exists by oddness. For $b=0$ the correction in (4) is $O(N)$ along a ray in this direction, since $q$ stays constant. For $b>0$ and $x|_K\ne0$, choose the direction with $x\ne0$ as well, so the correction eventually vanishes. If the linear part of $t$ vanishes on $K$, the correction is at most $O(N^2)$ on such a ray even when $x|_K=0$. These are all polynomial escapes on the lattice. There remains precisely the case
$$
              b>0,\qquad x|_K=0,\qquad t_{\rm lin}|_K\ne0.            \tag{5}
$$

## Interpolating until one square disappears

In (5) choose rational affine coordinates $(x,v,u)$ with $u$ along $K$,
$$
          D=d x^2+D_0(v),\quad d>0,\quad D_0\succ0,\qquad
                             t=\tau(u)
$$
for a nonzero linear form $\tau$. Complete the square on the quotient by $K$ while retaining $x$ as the first coordinate. Choose lifts of the quotient in $\ker t_{\rm lin}$, then shift the origin along $K$. Empty $v$ blocks are allowed. Use $N=1+\|(x,v,u)\|$ from here on.

Set
$$
 \gamma=\min(b,d/\lambda),\qquad \beta=\gamma/b,\qquad
 S_0=S-\beta(\lambda x^2-t),\qquad
 G=(d-\gamma\lambda)x^2+D_0(v).
$$
The top of $S_0$ is positive definite by (2) and restricts on $K$ to $A_K=A|_K$. Put $\ell_0=bS_0+q-G$, which is affine, and write **now** $C=S_0\ell_0+c$. The distance from the interpolant to the endpoint is
$$
 w=s-S_0=\beta(\lambda x^2-t)_++(1-\beta)(t-\lambda x^2)_+ .
$$
Thus
$$
             f(s,z)=S_0G+C+w[bS_0+G+\ell_0+bw].                     \tag{6}
$$
Either $\beta=1$, so the interpolant is the second bound itself, or $d=\gamma\lambda$, so $G$ is independent of $x$. Both can hold.

**Necessary sign tests.** Unless there is a polynomial escape,
$$
               C_3(0,0,u)=\tau(u)R(u),\qquad
                      0\preceq R\preceq\gamma A_K.                   \tag{7}
$$
Indeed along directions in $\ker\tau$ inside $K$, the correction with $w$ has at most quadratic growth. Both signs of the direction are available. This forces the indicated divisibility. In a direction $u_*$ with $\tau(u_*)<0$, keeping $x,v$ bounded gives cubic coefficient
$$
                  \tau(u_*)[R(u_*)-\gamma A_K(u_*)].
$$
It must be nonnegative. By evenness and continuity this proves the upper bound everywhere.

If $\beta=1$, do the same with $\tau(u_*)>0$, where $w$ eventually vanishes, to get $R\succeq0$. Otherwise $d=\gamma\lambda$. If $R$ were negative somewhere we could take rational $u_*$ with $\tau(u_*)=1$ and $R(u_*)<0$. Let $x$ grow, $v$ stay fixed and
$$
                            u=\lambda x^2 u_*+O(1).
$$
Then $w$ stays bounded and $G$ is fixed. In (6) the term $tR(u)$ has negative leading coefficient at degree six in $x$, and every other term has degree at most five. Here and below bounded rounding of a rational polynomial onto a product grid is possible with **constant** errors on a progression, since all fractional parts are periodic. Thus strict failure of a test gives an explicit polynomial path. All sign tests use rational forms on rational spaces and strict inequalities admit rational witnesses.

**An additional test in the flat case.** Suppose $d=\gamma\lambda$. Let $xQ(u)$ be the part of $C_3$ linear in $x$ and quadratic in $u$. Then we must have
$$
              Q|_{\ker R}=0,\qquad |Q(u)|\ll\sqrt{R(u)}\|u\| .       \tag{8}
$$
For a failure of vanishing choose rational $u_*\in\ker R$ with $Q(u_*)\ne0$. If $\tau(u_*)\ne0$ normalize it to one and use the same path as above. Now $R(u)=O(1)$, so the leading term is $\lambda^2 x^5 Q(u_*)$, negative for one sign of $x$. If $\tau(u_*)=0$, take rational $\tau(u_1)=1$ and use
$$
                    u=x^4u_*+\lambda x^2 u_1+O(1).
$$
Here $tR(u)=O(x^6)$ and $w$ stays bounded. The leading term is $x^9 Q(u_*)$, with all others $O(x^8)$. Again one sign escapes. Once vanishing holds, split $u$ along $\ker R$ and a complement. Every term of $Q$ uses at least one complementary coordinate, whose size is $O(\sqrt{R(u)})$. This proves (8).

## Covering the entire sublevel

Assume the tests have passed. We show that every point of the sublevel, apart from an effective bounded ball, has either $x,v$ bounded, or $d=\gamma\lambda$ and $v,w$ bounded. Take $N$ large enough that $S_0\gg N^2$ and $bS_0+\ell_0\gg N^2$. The following constants are uniform on the indicated regions.

* For $t<0$ keep the full term $bw S_0$. One has
  $$
       tR+bw S_0=\gamma\lambda x^2 S_0+(-t)(\gamma S_0-R).
  $$
  By (7) the second summand is bounded below by $-O((1+|x|+\|v\|)N^2)$, since $S_0-A_K=O((1+|x|+\|v\|)N)$ and $|t|\ll N$. The same error bound applies to $C-tR$ and to $w\ell_0$, using $w\ll x^2+N$. Keep $S_0G$ and drop $w(G+bw)\ge0$. Thus the positive terms include $S_0(d x^2+D_0(v))$, and comparison with $B$ bounds both $x$ and $v$.
* For $t\ge0$, $tR\ge0$. If $d>\gamma\lambda$ then $S_0G$ controls $N^2(x^2+\|v\|^2)$. If $\lambda x^2>2t$ the same control follows from $S_0G$ together with $w(bS_0+\ell_0)$ since $w\ge\beta\lambda x^2/2$. In either case use the same bound on $C-tR$ to conclude.
* This leaves $d=\gamma\lambda$ and $0\le\lambda x^2\le2t$. Here $x^2\ll N$, so
  $$
                  C=tR+xQ+O((1+\|v\|)N^2).
  $$
  By (8), $|xQ|\ll\sqrt{tR}\,\|u\|$, hence $|xQ|\le tR/2+O(N^2)$. Formula (6) is bounded below by
  $$
              c_1(\|v\|^2+w)N^2-C_2(1+\|v\|)N^2
  $$
  with effective $c_1>0$. Thus $v,w$ are bounded.

For bounded $x,v$ fix their values. On either side of $t=\lambda x^2$, $w$ is affine, $G$ is constant and (6) is cubic on a half-space. Use the half-space algorithm. For the last case fix $v$. When $0<\beta<1$, bounded $w$ bounds $|t-\lambda x^2|$. When $\beta=1$ this still holds on $t\le\lambda x^2$. Fix each possible difference. After substituting $t=\lambda x^2+\text{constant}$ in (6), $G$ and $w$ are constant. The degree in the remaining free coordinates in $\ker\tau$ is at most two by (7). Apply the second elementary consequence above. Finally, if $\beta=1$ and $t\ge\lambda x^2$, $w=0$ throughout that side. Now (6) is a cubic on a [single rank-one quadratic inequality](one-square.md#the-one-square-theorem). This solves the last piece. Every returned path lifts to the endpoint in (1), using the eventual sign of the polynomial difference of bounds. This proves decidability.

## Two squares in the difference suffice for hardness

Use the [fixed cubic with one moving square](../../../10-Signed-Cubic-Equations/gram/two-guard.md#realizing-the-test-by-one-cubic), writing $J_n$ for its objective (11), $Y=(X,M)$, $a=X^2+M^2$, and $z$ for its full variable list, including $t$ and the free variables. Its dependence on $t$ is exactly $C t\|w\|^2$ where $C=128^2$ and $w$ includes a literal one. Take
$$
    \rho=1+\|z\|^2,\qquad H\ge\rho+a-t,\quad H\ge\rho,\qquad
                 \Phi_n=J_n+(C+1)H(H-\rho).
$$
The two tops are positive definite and their difference has rank two. Let $z'$ replace $t$ by $\max(t,a)$. For every feasible point, $H-\rho\ge(a-t)_+$ and $H\ge\rho\ge\|w\|^2$, so
$$
                   \Phi_n\ge J_n(z')+H(H-\rho).                      \tag{9}
$$
All original feasible points lift with $H=\rho$ and unchanged value. On a positive input they already give every integer and a polynomial path to minus infinity. On a negative input they give every nonnegative integer, and (9) excludes anything else. If $H>\rho$ is integral the last term is at least $H$, so the sublevels in this region are bounded. If $H=\rho$, coercivity and the unique minimum at $z=0$ follow from the original theorem. The minimum lifts to $(0,1)$. Every infinite feasible straight ray is vertical and the new square in $H$ forces growth on it. $\square$
