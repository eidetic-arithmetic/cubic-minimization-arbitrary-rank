# Prime denominators down to tail mass $M^{-1/4+\epsilon}$

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Exact checks](check_prime_quarter.py) · [The prime-grid distribution](prime-grid.md#1-the-two-ranges) · [Four denominators](fixed-prime.md#2-the-cost-of-four-denominators) · [Three-shift character estimates](../../../../../research/incident-recovery/volume-ii/three-shifts/dec26/pair-residues.md#cancellation-in-one-long-variable)

## The range for an algebraic ray

Keep [the hypotheses and notation of the prime-grid law](prime-grid.md#1-the-two-ranges). In particular $p=(1,p')$ has $n\ge2$ rationally independent real algebraic coordinates and the translate $a+\mathbb R p$ with algebraic $a=(0,a')$ contains no rational point. Use rational $\beta>0$ with $e=(n-1)\beta-1>0$, $R=M^{n/e}$. For prime $m\in[M,2M]$ write $H_m$ for the last $T=x_0\ge2$ on $m^{-1}\mathbb Z^n$ with $T^\beta(x'-Tp'-a')\in A$, a fixed box or solid ellipsoid with interior. Use uniform mean and probability over these primes.

**Theorem.** For fixed $0<\delta<\kappa$ with
$$
                e\kappa<\min\left\{\frac14,
                      \frac{n(1+\beta)}{(2n-1)e}\right\},          \tag{1}
$$
there is $c>0$ such that uniformly in $M^\delta\le\tau\le M^\kappa$,
$$
   \Pr_p(H_m\ge R\tau)=
      \frac{\operatorname{vol}(A)}{e}\,\tau^{-e}
                     \mathbb E_p(m/M)^n\, (1+O(M^{-c})).
$$
The same conclusion holds for least denominators. For the [actual shifted triangle](last-visit.md#the-actual-cubic-objective), every fixed rational orthant sublevel above $-3/8$ has a visit with prime denominator at height at least
$$
                               M^{25/6-o(1)}.
$$
Indeed $n=6$, $\beta=1/2$, $e=3/2$, so one can take any $\kappa<1/6$ in place of the [classical $1/12$](fixed-prime.md#1-the-range). The [comparison with its two ellipsoids](prime-grid.md#5-typical-heights-and-moments) works unchanged.

We use the Dirichlet case of [OpenAI's extended Riemann theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L104-L117). For primitive characters this also follows from cyclotomic Dedekind zeta factorization, and the extra Euler factors for imprimitive characters have zeros only on $\Re s=0$. This makes the main term at a rational phase decay like the inverse denominator. That still leaves many close rational approximations to the frequencies in a short ball. They can include many independent directions for the *same* denominator. Two packing bounds give a square-root limit on this multiplicity. One then chooses the number of summands in an additive relation according to the accuracy of the rational approximations.

## A rational phase with a moving error

Put $\mathrm e(x)=\exp(2\pi i x)$. For any real $\theta$ take a reduced fraction $k/q$ with $1\le q\le\sqrt M$, $Y=M|q\theta-k|\le2\sqrt M$ by Dirichlet approximation. For $P_0=\max(q,Y)$,
$$
  S(\theta)=\sup_{I\subset[M,2M]\ {\rm interval}}
    |\mathbb E_p\mathbf1_I(m)\mathrm e(m\theta)|
       \ \le\ M^{o(1)}\big(P_0^{-1}+(P_0/M)^{1/2}\big).           \tag{2}
$$

Here are details for uniformity in the interval and phase. Start with von Mangoldt weights and a smooth cutoff $\psi(x)$ for $I/M$, supported in $[1/2,3]$, obtained by convolving with a fixed nonnegative smooth probability kernel scaled to radius $1/M$. This costs $O(\log M)$ before normalization.

On the units modulo $q$ expand $\mathrm e(km/q)$ in multiplicative characters. Their coefficients have sum of absolute values at most $\sqrt q$ by Parseval, and the principal coefficient is $\mu(q)/\varphi(q)$ by inclusion-exclusion. Omitting nonunits costs $O(\log^2 M)$, counting prime powers. Set $f(x)=\psi(x)\mathrm e(M(\theta-k/q)x)$ and $Z=1+Y/q$. For each character the smoothed Mangoldt sum is
$$
 \mathbf1_{\chi\ {\rm principal}} M\widehat f(1)
                           +O(M^{1/2+o(1)}\sqrt Z),
       \qquad \widehat f(s)=\int_0^\infty f(x)x^{s-1}\,dx.
$$
Indeed in Mellin inversion against $-L'/L(s,\chi)$ shift from 2 to $1/2+1/\log M$, crossing just the indicated pole. On the new line the logarithmic derivative costs at most a fixed power of $\log(M(2+|\Im s|))$. To see this remove the principal pole by $(s-1)/(s+1)$ when present. On discs centered at $2+it$ of radius $3/2-1/(4\log M)$ the resulting function is nonvanishing by the cited theorem, with polynomial growth in $q(2+|t|)$ by period summation and the ordinary zeta bound. Apply Borel–Carathéodory to its logarithm, whose central value can be taken bounded, then Cauchy's estimate on the smaller discs with margins $1/(4\log M)$. This also justifies the horizontal shifts by rapid vertical decay.

The weighted $L^1$ norm of $\widehat f$ on the new line including these logarithms is $\ll M^{o(1)}\sqrt Z$. For $|t|\le100 Z$ use Cauchy–Schwarz and Mellin Plancherel. For $100Z<|t|\le M^4$ integrate once in the combined phase $2\pi M(\theta-k/q)x+t\log x$, using $\|\psi'\|_1=O(1)$, to get $O(1/|t|)$. Further out integrate twice in $\log x$ to get $O(M^2/t^2)$. Finally $\widehat f(1)\ll1/Z$ by variation. The principal contribution divided by $M$ is $\ll M^{o(1)}/(qZ)$ and the error after summing the characters is $\ll M^{-1/2+o(1)}\sqrt{q Z}$. Removing higher prime powers and applying partial summation proves (2).

## Many directions at the same denominator

Take $\kappa_1>\kappa$ still satisfying (1) and put
$$
       u=e\kappa_1,\qquad
       b=\min\left\{\frac{1-u}{n+1},\frac{(1+\beta)/e-u}{n-1}\right\}.
$$
Then $nb>u$ and $u<1/4$. Use the [dual description and first minima](fixed-prime.md#3-one-direction-for-each-denominator). For $1\le\rho\le M^{\kappa_1}$ let $D=\rho^e$, $H=M R\rho$, $E=M(R\rho)^{-\beta}$ and
$$
  \Gamma_\rho^*=\{(H r\cdot p,E r'): r=(r_0,r')\in\mathbb Z^n\},
  \quad v=(0,-a'/E),\quad\theta_\xi=\xi\cdot v,
$$
$$
  \Lambda_z=\{(M^{1-z}(k-\theta_\xi),\xi):
                 k\in\mathbb Z,\ \xi\in\Gamma_\rho^*\}.
$$
Uniformly for $0\le z\le1/4$ we have
$$
 \lambda_1(\Gamma_\rho^*)\ge D^{-1/n}M^{-o(1)},\qquad
 \lambda_1(\Lambda_z)\ge M^{b-z/(n+1)-o(1)}.                       \tag{3}
$$
The proof works in this enlarged range. With both leading forms retained on a rational subspace, the scale product is at least $M^{1-u-z}$ in dimension at most $n+1$. With just $r\cdot p$ retained for $r\ne0$ it is at least $M^{(1+\beta)/e-u}$ in dimension at most $n-1$. These are precisely the [two cases of the product argument](prime-grid.md#2-avoiding-rationals-as-well-as-integers). If $r=0$ the bound is immediate.

Choose $u<\sigma<1/4$. At each nonzero $\xi\in\Gamma_\rho^*$ of norm at most $M^\eta$, for $\eta$ small, take one approximation as in (2). There are at most $D M^{n\eta+o(1)}$ modes by (3). It suffices to handle $P_0\le M^\sigma$, since all other modes together cost a negative power by (2). Split by dyadic ranges
$$
                    Q\le q<2Q,\qquad P\le P_0<2P.
$$
Write $p_*=\log_M P$ and $z=\log_M(P/Q)$. We have $p_*\ge b-\eta-o(1)$ by (3) at $z=0$ applied to $(M(k-q\theta_\xi),q\xi)$. Empty groups can be ignored.

**Multiplicity bound.** At a fixed denominator $q$ in this group the number of modes is at most
$$
                            P^{1/2}M^{O_n(\eta)+o(1)}.              \tag{4}
$$

To prove it, pass to the lattice containing $\Lambda_z$ with index $q$ obtained by allowing $k\in q^{-1}\mathbb Z$. The vectors
$$
                   (M^{1-z}(k/q-\theta_\xi),\xi)
$$
lie there in a ball of radius $O(M^\eta)$, since $Y<2P$. Let their span have dimension $j\ge1$. Projection to $\xi$ and packing in dimension at most $j$ by (3) bounds their number by $M^{ju/n+O_n(\eta)+o(1)}$, since just one fraction was chosen per mode.

On the other hand the determinant of the larger lattice in this span is at least
$$
                     q^{-1}M^{j(b-z/(n+1))-o(1)}
$$
by intersecting $\Lambda_z$ with the same span and using its first minimum. The span already has $j$ independent vectors in the ball. The number in the ball is therefore at most a constant times its $j$-volume divided by this determinant. For instance the independent vectors bound the covering radius by a constant times the radius of the ball, so disjoint fundamental cells fit in a fixed dilation. This gives
$$
                 \ll P M^{-jb+O_n(\eta)+o(1)}
$$
since $j\le n+1$ and $q\ll P M^{-z}$. The geometric mean of the two bounds proves (4) by $nb>u$.

## Choose the order of the relation

Let $K$ be the number of modes in one $Q,P$ group and $A_0$ the largest multiplicity for one denominator. For any fixed integer $r\ge2$ with $2r p_*<1$ by a fixed margin,
$$
                    K\le D^{1/r} A_0^{1-1/r}
                                    M^{O_n(\eta)+o(1)} .           \tag{5}
$$

Indeed take the additive energy counting equal sums of $r$ modes on each side. The linear phases give equal sums too. The $2r$ rational approximations then satisfy the exact same relation. Their error costs $O_r(P/(MQ))$ while a nonzero difference has size at least $(2Q)^{-2r}$ and $P Q^{2r-1}\le P^{2r}$.

In each such relation every prime power dividing a denominator divides at least two denominators. As in [the four-term argument](fixed-prime.md#2-the-cost-of-four-denominators), encode the denominator tuple by one factor for each subset of positions of size at least two, putting one copy of each prime for each power into the factor indexed by the positions containing that power. For each position its incident factors multiply to its denominator, giving $M^{o(1)}$ choices per denominator for fixed $r$.

First restrict to denominators carrying between $a_0$ and $2a_0$ modes, with $a_0$ dyadic. Write $K'$ for the restricted count. There are at most $(K'/a_0)^r M^{o(1)}$ denominator tuples by the entropy covering inequality. Indeed each factor enters at least two of the $2r$ projections to one position's incident factors and each projection has size at most $(K'/a_0) M^{o(1)}$. For each tuple choose any $2r-1$ modes. Their sum relation fixes the last one, giving at most $(2a_0)^{2r-1}$ possibilities. Thus the restricted energy is at most
$$
                         (K')^r a_0^{r-1} M^{o(1)} .
$$
There are at most $D M^{n\eta+o(1)}$ different sums by (3) and packing. Cauchy–Schwarz gives $(K')^{2r}\le D M^{n\eta+o(1)}(K')^r a_0^{r-1}$. Summing the resulting bounds over the logarithmically many classes gives (5).

Choose a constant $4\sigma<\lambda<1$ and take
$$
                   r=\left\lfloor\frac{\lambda}{2p_*}\right\rfloor .
$$
For $\eta$ small and $M$ large we have $b/2\le p_*\le\sigma$, hence $2\le r\le 1/b$ and $2rp_*\le\lambda$. By (4) and (5),
$$
      K/P\le
            M^{[u-(r+1)p_*/2]/r+O_n(\eta)+o(1)}.
$$
Since $(r+1)p_*/2>\lambda/4>u$, this saves a fixed power uniformly for sufficiently small $\eta$.

## Return to the grids

The square-root error in (2) summed over **all** modes under consideration costs at most $M^{u-1/4+n\eta+o(1)}$. The inverse-size term for $P_0>M^\sigma$ costs at most $M^{u-\sigma+n\eta+o(1)}$. For the rest sum the estimates for $K/P$ over the dyadic ranges. Thus
$$
                      M^{\eta/3}
        \sum_{0<|\xi|\le M^\eta} S(\theta_\xi)\ll M^{-c}
$$
for a fixed $c>0$, shrinking $\eta$ again if necessary. Here and above $M^{o(1)}$ losses in the geometry can be replaced by arbitrarily small fixed powers using [OpenAI's effective exceptions](../general/diagonal.md#1-a-uniform-statement-for-arbitrary-scales).

Apply the [smoothing and summation on prime grids](prime-grid.md#3-smooth-the-projected-set). Each dyad uses $O(M^{\eta/3})$ intervals, with Fourier coefficients $O(1/D)$, so this is a relative power saving in the projected count. The lattice for projected positions is separated on the dyads of the tail by [the same minimum estimate as before](prime-grid.md#4-the-prime-tail). For the discarded tail the all-grid maximum divided by $R$ has exponent at least the minimum of
$$
          1/e,\qquad (n-j)(1+\beta)/(e e_j),
                    \qquad j<n,\quad e_j=(j-1)\beta-1>0 .
$$
All exceed $\kappa_1$ by (1). Thus there is room for the fixed power of truncation in that summation. This proves the theorem. $\square$

The $1/4$ in (1) comes from summing the error of one character expansion at a time at the Dirichlet scale $\sqrt M$. Further progress near the all-grid extreme needs control of these errors together, or a direct count of prime values in the original lattice.
