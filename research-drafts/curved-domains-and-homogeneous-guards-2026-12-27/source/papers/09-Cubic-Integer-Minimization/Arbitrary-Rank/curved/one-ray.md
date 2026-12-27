# One recession ray and one or two convex quadratic inequalities

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [The rectangular construction](../../../10-Signed-Cubic-Equations/gram/paraboloid.md#the-two-verdicts) · [Checks](check_one_ray.py)

## The distinction

We minimize rational polynomials of total degree at most three on integral points, in arbitrary dimension. A convex quadratic inequality here means $q\le0$ with $q$ a rational polynomial of degree at most two and positive semidefinite quadratic part. No other side conditions are imposed.

**Theorem.**

1. For one convex quadratic inequality whose nonempty feasible set has a single recession ray there is an unconditional algorithm for emptiness, unboundedness below, and otherwise the exact minimum with an attaining integer point. It works on arbitrary full rational lattice cosets. It also handles bounded sets and recession cones that are lines.
2. For **two fixed inequalities** there are c.e.-complete unboundedness problems, even though both are epigraphs over the same full coordinate space of quadratic polynomials with positive definite quadratic parts, each has the same single vertical recession ray and the objective goes to **positive** infinity along every recession ray. In the bounded case the objective is coercive on the lattice and has unique minimum zero. In the other case it tends to minus infinity along an integer polynomial path of degree two.
3. On the very same fixed intersection a cubic nonnegative throughout the real feasible set can have integer minimum zero or one according to a c.e.-complete bit. The origin is the unique integer minimizer in the latter case. Only one added square of a linear form has to change.

Thus the number of inequalities is sharp here. Each instance family has fixed dimension and fixed cubic top. This compares curved sets. For polyhedra the [rank and escape questions](../README.md#cubic-integer-minimization-in-arbitrary-rank) have different hypotheses.

## One inequality

First substitute a basis and offset for the lattice. If the quadratic part of $q$ is positive definite, completion of the square bounds every coordinate. More generally the recession cone, in the nonempty case, is the intersection of the kernel of the quadratic part with the half-space where the linear part is nonpositive. Indeed the leading coefficient forces a direction into this kernel and then all cross terms disappear. A cone of span one therefore has one-dimensional kernel. Split off its primitive integral generator by a unimodular basis change.

If the linear part vanishes on this generator, membership is independent of the last coordinate. Only finitely many transverse vectors work, leaving ordinary univariate optimization on a line. Otherwise choose sign so that the last coordinate $h$ must satisfy
$$
                 h\ge S(z),
$$
where $S$ has positive definite quadratic part in the transverse variables. With no such variables one has univariate optimization on a half-line. Emptiness of the real set can also be tested before these steps by real algebraic decision.

Split $z$ into residue classes modulo a common denominator of $S$. In each class substitute $z=a+M z'$ to make the fractional part constant, so $\lceil S(a+M z')\rceil$ is a quadratic polynomial with the same positive definite leading part as $S(a+M z')$. Relabel it $s(z)$. We may now take the domain to be $z\in\mathbf Z^d,\ h\in\mathbf Z,\ h\ge s(z)$.

Write the objective
$$
           f=A h^3+(\ell(z)+b)h^2+q_2(z) h+c(z),
$$
where $\ell$ is homogeneous linear and the last two coefficients have degrees at most two and three. In the following bounds the constants and thresholds are effective. Use rational lower bounds on the positive eigenvalues and sums of absolute coefficients for the lower-order terms.

* If $A<0$ the last ray suffices for unboundedness. If $A>0$, feasibility gives $\|z\|\ll\sqrt h$ for $h$ large, so every other term together is $O(h^{5/2})$. A single feasible value therefore bounds the search. If $A=0$ and $\ell\ne0$, choose an integral $z$ with $\ell(z)+b<0$ and use its ray. The same works with $\ell=0,b<0$.
* Suppose $A=\ell=0,\ b=0$. Test whether $q_2$ is ever negative on the integer lattice. This is elementary quadratic minimization. A negative direction of the top can be taken rational. For a semidefinite top, split its rational kernel unimodularly. A nonconstant linear part on the kernel is unbounded below. Otherwise enumerate a bounded ellipsoid on the complementary lattice. A negative value gives unboundedness on a vertical ray. If there is none, always take $h=s(z)$.
* Suppose $A=\ell=0,\ b>0$. Let $s_2$ denote the homogeneous top of $s$ and put $D=b s_2+(q_2)_{\rm hom,2}$. If $D$ takes a negative value, use integral multiples of a rational negative direction and $h=s(z)$, whose quartic top is $s_2 D$. Otherwise the derivative at the lower endpoint has quadratic part $2b s_2+(q_2)_{\rm hom,2}=b s_2+D$, positive definite. Beyond a computable ball the derivative is positive there and increasing in $h$. Thus take the lower endpoint, keeping also the univariate constrained minima for the finitely many $z$ in the ball.

In either surviving case it suffices to minimize
$$
                        s_2(z)D(z)+C(z)                            \tag{1}
$$
globally on $\mathbf Z^d$, where $D$ is positive semidefinite and $C$ has degree at most three. In the case $b=0$ take $D=(q_2)_{\rm hom,2}$, semidefinite by the integer sign test. Taking the global endpoint minimum is valid even with the finite extra searches, as the endpoint is always feasible.

### Removing the last quartic

Split $z=(v,u)$ unimodularly along the rational kernel of $D$, so $D$ is positive definite on $v$ and zero on $u$. If the pure cubic in $u$ in (1) is nonzero then with $v=0$ one sign of the multiples of an integral direction gives unboundedness. Otherwise for $V=\|v\|\ge1$ and $U=\|u\|$ we have
$$
       s_2 D\ \ge c_0 V^2(V^2+U^2),\qquad
       |C|\ \le c_1 V(V^2+U^2)
$$
for computable $c_0>0,c_1\ge0$. For the second estimate every cubic monomial has a factor in $v$. Thus a computable bound on $V$ suffices to beat any given feasible comparison value, uniformly in $u$. For each of the finitely many $v$ left, (1) is at most quadratic in $u$. Use the elementary quadratic procedure above. This also covers $D=0$ by taking only $v=0$. Retain an optimizer through each substitution and compare the finitely many residue classes. This proves part 1.

## Two upward paraboloids

Use the two cubic objectives from [the fixed paraboloid](../../../10-Signed-Cubic-Equations/gram/paraboloid.md#the-two-verdicts). Fix the same slots for both, padding by zero reports as there. Write
$$
     z=(x,t,w,Z),\qquad s=\|x\|^2,\qquad \rho=\|z\|^2 .
$$
Introduce a single new coordinate $H$ and impose the two fixed inequalities
$$
                   H\ge \rho,\qquad H\ge \rho+s-t.                 \tag{2}
$$
Each transverse quadratic part is positive definite. The intersection has the single upward vertical recession ray. For either initial cubic $J$ add the penalty
$$
                     J^*=J+M H(H-\rho),                           \tag{3}
$$
with a fixed positive integer $M$ chosen below. For each fixed $z$ this tends to positive infinity as $H\to+\infty$.

Both original objectives use a positive integer coefficient $c$ on
$$
                  R_L=(t-s)\|w\|^2+\|Z-xw^t\|_F^2+\|L\|^2 .
$$
For the nonnegative problem $c=2$, and for unboundedness $c=K^2+1$. Put $\delta=H-\rho$ and $t'=\max(t,s)$. On (2), $\delta\ge (s-t)_+$ and $H\ge\|w\|^2$. Thus with $M\ge c+2$,
$$
  c R_L+M H\delta
     \ \ge\ c\left((t'-s)\|w\|^2+\|Z-xw^t\|_F^2+\|L\|^2\right)
                     +2H\delta.                                  \tag{4}
$$
The reports in this inequality are always taken at the original $t$.

In [the nonnegative case](../../../10-Signed-Cubic-Equations/gram/paraboloid.md#the-nonnegative-cubic), (4) proves real nonnegativity. At cost at most one on the lattice we have $H\delta=0$, so $\delta=0$ since $0\le\delta\le H$. This restores $t\ge s$. Conversely every feasible point of the original problem lifts by $H=\rho$. This preserves the minimum and the asserted uniqueness.

In [the unboundedness construction](../../../10-Signed-Cubic-Equations/gram/paraboloid.md#an-integral-ray-or-a-coercive-restriction), $L$ is independent of $t$. Thus on a negative input the [uniform estimate (4)](../../../10-Signed-Cubic-Equations/gram/paraboloid.md#preventing-a-nearly-correct-calculation-from-escaping) there applies at $t'$ and gives
$$
                 J^*\ge t^2+s+R_L(x,t',w,Z)+2H\delta .
$$
In a sublevel $t$ and $x$ are bounded. For each remaining integral $x$ the positive definite form at $t'=s$ bounds $w,Z$, and $H(H-\rho)$ then bounds $H$. The origin is the unique zero. For a positive input use the integral ray in $z$ given there and put $H=\rho(z)$ along it. Then (2) holds, (3) leaves the objective unchanged, and $H$ is a quadratic polynomial in the ray parameter. This proves parts 2 and 3.

The [single moving coefficient and square variants](../../../10-Signed-Cubic-Equations/gram/paraboloid.md#one-moving-coefficient-or-square-on-a-fixed-region) use the same penalty after including $u$ in the transverse squared norm. The two top matrices in (2) can even be arbitrarily close in relative size. Replace $\rho$ everywhere by $R\rho$ with any fixed integer $R\ge1$. The proof needs only that this quantity dominates $\|w\|^2$ and vanishes at the origin.

### Smooth boundary

The same integral examples work on a single smooth strictly convex semialgebraic epigraph with one recession ray. Put $a=s-t$ and replace (2) by
$$
        H\ \ge\ \rho+\tfrac12\left(a+\sqrt{a^2+1}-1\right).
$$
The added function is convex and nondecreasing in $a$, and $\rho$ is strongly convex. Its boundary differs vertically from the old one by a number in $(-1/2,0]$ since $\sqrt{a^2+1}-|a|\in(0,1]$. As the old boundary is integer valued on lattice arguments, the feasible integer points are identical. Here the algebraic boundary is of higher degree. Real nonnegativity in part 3 was proved on (2) and is not required on the enlargement.
