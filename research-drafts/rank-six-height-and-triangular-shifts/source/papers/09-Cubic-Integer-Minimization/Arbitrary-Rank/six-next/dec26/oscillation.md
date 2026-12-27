# Cubic last heights with no constant typical law

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The translated lattice](typical.md#the-translating-lattice) · [Power law above the typical height](last-visit.md#a-distribution-for-the-last-height)

## A fixed cubic can oscillate

**Theorem 1.** In every odd dimension $n\ge5$ there are a rational cubic $f$, a full-dimensional pointed rational polyhedral cone $C$ and a rational number $\ell$ with the following properties.

* The cubic is bounded below on the cone. Its leading form is nonnegative there and vanishes on just one ray, interior away from the origin, with positive definite transverse Hessian. The stationary line contains no rational point. The recession rank is $n$.
* For each sufficiently large $m$ let $H_m$ be the **largest first coordinate** among points of the cone with $f\le\ell$ and least denominator $m$. Put
  $$
               e=(n-3)/2,\qquad R=M^{n/e}.
  $$
  For $M\to\infty$ through the integers, the limit points of
  $$
               \frac1{M+1}\#\{M\le m\le2M:H_m\ge R\}               \tag{1}
  $$
  fill a nondegenerate closed interval. Its upper end can be bounded below by a positive constant depending only on $n$, while the lower end can be made arbitrarily small by the choice of the **fixed** cubic.
* For any fixed $0<q<e$ the examples can be chosen so the normalized moments
  $$
                  \frac1{M+1}\sum_{M\le m\le2M}(H_m/R)^q           \tag{2}
  $$
  also have a nondegenerate interval of limit points. In particular the **mean** can oscillate in every odd rank at least seven.

The same examples work when any point on the grid $m^{-1}\mathbb Z^n$ is allowed. There is a logarithmic average in $M$ in each case. We will give the entire continuous function on a compact group that supplies these limits. This concerns last visits to a sublevel. A last visit need not minimize the objective.

## When the coordinates form a field basis

First consider an arbitrary real algebraic ray $p=(1,p_1,\ldots,p_d)$ whose entries are a basis of a number field $K\subset\mathbb R$ over $\mathbb Q$, $d=n-1$. Use the setting of [the typical-height theorem](typical.md#the-translating-lattice) with $B=1$. Assume its scale separation $S/R\ge M^\sigma$ for some $\sigma>0$. Use a box or solid ellipsoid $A$ of positive volume as there. The probability at threshold $\tau>0$ obtained by substituting a unimodular lattice $B_0$ into that theorem is denoted by $P_\tau(B_0)$, with the appropriate convention on residue deletions.

Let $J=\sum_i\mathbb Z p_i$, including $p_0=1$, and $J^*$ its trace dual. In the real space of embeddings, separate the specified embedding, calling its coordinate $X_0$. Use $X'$ for the others, including both members of each conjugate pair with conjugate values. Write $\Sigma$ for the embedding map. Then every $z=(h,y)$ in $\mathbb Z^n$ is uniquely
$$
             z_i=\operatorname{Tr}(p_i x),\qquad x\in J^*.
$$
In particular $y-p'h=D X'$ for $X=\Sigma x$, with $D$ the invertible real linear map
$$
            (D X')_i=\sum_{\rho\ne0}(\rho(p_i)-p_i)X_\rho ,
                       \qquad i=1,\ldots,d.
$$
Invertibility follows by column subtraction in the embedding matrix.

Write $H=MR$. The actual unimodular lattice used in the probability is
$$
 \Gamma_H=(I+O_p(H^{-1-1/d}))\,(1\oplus D)\,g_{\log H}\Sigma J^*,
 \qquad g_t=(\exp(-t),\exp(t/d),\ldots,\exp(t/d)).                 \tag{3}
$$
Here the first factor is a determinant-one shear depending on the chosen basis. Indeed the first coordinate must be $h/H$, so add $H^{-1-1/d}$ times the sum of components after applying $D^{-1}$ to the transverse coordinates. The power $1/d$ uses $HE^d=1$ in the typical-height theorem. The lattice before shearing is therefore unimodular too.

Take the connected group of norm-one componentwise multipliers with positive real entries at real places and arbitrary nonzero complex multipliers at complex places. Divide by the image of the totally positive units of the order $\{u\in K:uJ\subseteq J\}$. This is a compact abelian group by Dirichlet's unit theorem, since the phase factors are compact. The units also preserve $J^*$ by the trace pairing. Let $G$ be the closure in this group of $\{g_t:t\in\mathbb R\}$. It is compact and connected. The map
$$
                   g\longmapsto B_g=(1\oplus D)g\Sigma J^*
$$
is well-defined and continuous. We make no independence assumption about logarithms.

For every fixed $\tau>0$, the actual fraction of grids reaching $R\tau$ differs by $o(1)$ from
$$
                        P_\tau(B_{g_{\log H}}).                     \tag{4}
$$
Indeed (3) has vanishing shear and the [model is continuous on lattices](typical.md#reading-the-dependence-on-shape). Compactness makes this comparison uniform in the phase for the fixed ray. Use the typical-height theorem.

All phases occur as subsequential limits, with logarithmic sampling measure equal to Haar probability on $G$. To see this, $\log H=(1+n/e)\log M$. Every nontrivial continuous character on $G$ restricts on the dense flow to $\exp(i\alpha t)$ with $\alpha\ne0$. For $c\ne0$ the sum $\sum_{m\le X}m^{-1+ic}$ is bounded by comparison to its integral. Character approximation therefore gives Haar measure after weighting by $1/M$ and dividing by $\log X$. Haar measure has full support. This proves the assertion on phases and gives the logarithmic average of (4) by integration over $G$.

The same conclusions hold for (2) with continuous function
$$
                     g\longmapsto\int_0^\infty
                                q\tau^{q-1}P_\tau(B_g)\,d\tau .      \tag{5}
$$
The model probabilities are bounded by $\min(1,C\tau^{-e})$ by the initial expected count. For the actual grids the same bound with a fixed larger constant holds up to $\tau=M^{c_0}$ for some $c_0>0$. Indeed between $R$ and $R M^{c_0}$ use [the dyadic pair bound (5)](last-visit.md#the-part-of-the-tail-with-no-collisions). The part beyond the upper endpoint is bounded by the tail theorem (1) there for $c_0<\sigma/2$. To control the integral beyond $M^{c_0}$, (2) of the last-visit theorem gives
$$
    \#\{m:H_m/R\ge\tau\}/(M+1)\ll_\epsilon M^\epsilon \tau^{-e}
$$
for arbitrary $\epsilon>0$. Taking $\epsilon<c_0(e-q)$ shows uniform integrability along the sequence. Thus (4) and integration of the tails prove the moment comparison. Connectedness gives a closed interval of limit values for each statistic.

## Building the rational cubic

Fix odd $n\ge5$ and take a sufficiently large integer $N$. Write $\xi$ for the positive root of
$$
                      X^n+X-N^{-n}=0.
$$
There is only one real root. The element $N\xi$ has degree $n$. Its reciprocal satisfies $X^n-N^{n-1}X^{n-1}-1=0$, which has precisely one root outside the unit circle and none on it by Rouché. In a proper factorization a monic integral factor would have all roots strictly inside, contrary to its nonzero integral constant term. Also $0<\xi<N^{-n}$ and the other conjugates tend as a set to the distinct roots of $X^d=-1$.

Use $p=(1,\xi,\ldots,\xi^d)$. For a real input vector $v$ let $X(v)$ be its coordinates in the columns $p^\rho$, with complex conjugate coordinates paired. Thus $X(p)$ is the first coordinate vector. This basis matrix and its inverse stay bounded in $N$ by the limiting Vandermonde determinant.

There is a rational homogeneous cubic $F$ singular at $p$ with the quadratic term $Q_0$ in $F(p+(0,z))$ satisfying
$$
                        c_n |z|^2\le Q_0(z)\le C_n |z|^2           \tag{6}
$$
for constants independent of $N$. Indeed the rational linear conditions $\nabla F(p)=0$ written in a field basis, then extended to the reals, are exactly singularity at all the conjugates. In $X$ coordinates they allow all cubic monomials with three distinct indices. In particular they allow the real cubic
$$
                     X_0\sum_{\{\rho,\bar\rho\}}X_\rho X_{\bar\rho},
$$
where each conjugate pair is counted once. On the complement $v_0=0$, projection to $X'$ is an isomorphism with uniformly bounded inverse and norm since $v_0=\sum X_\rho$. Thus (6) holds for this real form. Approximate in the rational linear solution space to retain it with slightly wider bounds.

Choose a rational homogeneous quadratic $Q$ satisfying $Q(p)=0$ outside the space of directional derivatives of $F$. The kernel has dimension $\binom n2$ over $\mathbb Q$ by the same coordinates, whereas the derivatives span at most $n$ dimensions and lie in that kernel. Minimize
$$
                    Q_0(z)+\nabla Q(p)\cdot(0,z)
$$
at $u'$ and put $u=(0,u')$. All coordinates and the minimum belong to $K$. Choose a rational linear form $L_0$ whose value at $p$ is minus this minimum, possible since the entries of $p$ form a basis. For $f=F+Q+L_0$ we have the exact identity
$$
             f(Tp+u+(0,z))=T Q_0(z)+f(u+(0,z)).                    \tag{7}
$$
If a rational $v$ belonged to $u+\mathbb R p$ then $\nabla(Q+\partial_v F)(p)=0$. In fact the transverse components vanish by stationarity, the missing component by pairing with $p$, using $Q(p)=0$, $\nabla F(p)=0$ and Euler's identity. The gradient is a rational linear map annihilating $p$, whose entries are independent over $\mathbb Q$, so the whole quadratic vanishes, a contradiction.

Take a closed rational box around $p'$ with $p'$ interior, sufficiently small, and cone it from the origin at first coordinate one to obtain $C$. By (6) the top form is positive in this cone away from the ray. In (7) we have $|z|\le\epsilon T+O(1)$ there with arbitrarily small fixed $\epsilon$ by the cone choice. Thus the cubic remainder is bounded below by $-T Q_0(z)/2-O(1)$ for large $T$, proving boundedness below. Choose $\ell$ rational with $1\le\ell-f(u)\le2$. All sufficiently late sublevel points then have $|z|\ll T^{-1/2}$.

Apply the preceding calculation at $\beta=1/2$ and
$$
                      A=\{z: Q_0(z)\le\ell-f(u)\}.
$$
The [moving ellipsoid comparison](typical.md#apply-residue-deletions-in-bands) uses only (7), positivity and an interior ray, so applies here as well. Explicitly the level test at $T$ changes the boundary value for the rescaled error by $O(T^{-1/2})$. Enlarge and shrink the fixed ellipsoid by any fixed arbitrarily small amount, then let that amount tend to zero in the expected counts of the difference. This gives (4) and the same upper bounds for the moment tails, while every sufficiently large denominator has a visit by [the lower bound on each grid](last-visit.md#a-visit-on-every-grid). Scale separation follows from the [projection formula](grid.md#1-the-scale-in-every-dimension). Only a projection of rank $n$ could bring the exponent down to $n/e$, by strict decrease of $j/((j-1)\beta-1)$ in its positive range. Such a projection is equivalent to a rational point on the line. The coordinate description here uses the **original** lattice of rational points.

## Two phases of the same ray

At the identity of $G$ the lattice $B_1$ consists of $(X_0,y-p'h)$ for all $(h,y)\in\mathbb Z^n$ and $X$ given by the embedding matrix inversion. Its shortest length is bounded below uniformly in $N$. Indeed the inverse sends $(X_0,z)$ first to $X' = D^{-1}z$ and then to $(h,y)$ by the embedding matrix. All these maps are uniformly bounded. The ellipsoids $A$ contain a fixed ball and are contained in another by (6). On $1\le t\le2$ the expected number of initial labels therefore has a fixed positive lower bound and the maximum number is uniformly bounded by packing. The single-label survival probability gives $P_1(B_1)\gg_n1$. Thus (5) is also bounded below for every fixed $q>0$ in its range.

For the phase $g=g_{d\log N}$ consider the same vector from $(h,y)=(1,0)$. Now it is
$$
                         (N^{-d} X_0,-N p').
$$
It is nonzero and of size $O_n(N^{-d})$. Thus $P_\tau(B_g)\to0$ as $N\to\infty$ for every fixed $\tau>0$, by the [projection bound along the short vector](typical.md#reading-the-dependence-on-shape) using a fixed enclosing ball for $A$. The bound $\min(1,C_n\tau^{-e})$ gives the same vanishing in (5) by dominated convergence.

Choose $N$ large **once**, so the two probabilities and, for the desired $q$, the two moments are separated. Keep every coefficient, cone and level fixed while $M$ varies. Both phases lie on the same flow in the same compact group. The sampling result makes both values limit points and fills the interval between them. This proves Theorem 1. $\square$

## Explicit rational tensors

There is also an explicit choice of $F,Q$ for every sufficiently large $N$. In the original coordinates $v=(h,y)$ put $P(v)=h\sum_{i=1}^d y_i^2$. Use
$$
 \begin{split}
 F(v)&=P(v)-\sum_\rho X_\rho(v)^2\,dP_{p^\rho}(v)
                         +2\sum_\rho X_\rho(v)^3 P(p^\rho),\\
 Q(v)&=y_1^2-h y_2 .
 \end{split}                                                       \tag{8}
$$
Each sum is rational by permutation of the embeddings. The formula deletes precisely the monomials with a repeated index in $X$, adding back the two excess subtractions on each pure cube.

To check (6) and the exclusion of directional derivatives, take the limit $\xi\to0$ in the embedding matrices. The other columns now have transverse entries $(\eta,\ldots,\eta^d)$ with $\eta^d=-1$. The bilinear dot products of these transverse columns are zero except between conjugate columns, where the value is $d$. Hence in this limit $X_\eta=d^{-1}\sum_{j=1}^d y_j\eta^{-j}$ and
$$
                 F=h\sum_j y_j^2-2d\sum_{\eta^d=-1}X_\eta^2 X_{\bar\eta}.
$$
In particular $Q_0$ tends to the identity matrix. In a derivative equal to $Q$ the coefficients of $h y_j$ would require the transverse direction $-e_2/2$. In $\partial_{y_2}F$ the coefficient of $y_j^2$ is
$$
       -\frac2{d^2}\sum_{\eta^d=-1}(2\eta^{-2}+\eta^{2-2j}),
$$
equal to $-2/d$ at $j=1$ and zero at $j=2$. The derivative in $h$ contributes equally to both squares. The difference required by $Q$ is one, whereas any derivative with those mixed coefficients gives $1/d$. Also the $n$ directional derivatives are independent by the same mixed coefficients and the derivative in $h$. Full rank of the augmented list persists for large $N$, proving (8) works.

The [exact construction check](check_oscillation.py) computes (8) at $N=32$ in dimensions five and seven, including the rational linear correction and a rigorous interval bound for the transverse Hessian. It checks the cubic construction, without a numerical separation claim for those particular parameters. The argument uses all $n$ conjugate directions as a basis. The six-coordinate shifted triangle in a degree-nine field does not have this property, so this example does not determine its set of limiting shapes.
