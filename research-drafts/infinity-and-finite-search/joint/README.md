# Simultaneous peaks for cubic minimizers

26 December 2026 · [Single comparator](../peaks.md) · [Question in the cubic transfer handoff](../../../../research/cubic-transfers/Handoff-2026-12-26.md#predict-the-largest-visit-from-simultaneous-approximation)

The same integer radius can admit several close comparisons to one cubic unit. The count at that radius is a product of the open exponent intervals. The [exact count at a jump](#the-count-at-every-radius) and its [largest subsequential coefficient](#extremal-radii) hold for dependent phases. The [joint distribution](#joint-logarithmic-law) uses Haar measure on the cyclic orbit closure. When that closure is the full torus, the [exact upper-tail asymptotic](#tail-on-the-full-torus) has a periodic factor depending on the sum of the integer interval lengths. For proper orbit closures, [the box-section tail and its rate](dependent-tail.md#the-rate-and-the-typical-large-visit) use the coordinate bases of the tangent space. The [rank-sixteen example](#explicit-independent-comparators) realizes two independent phases within a cubic minimizer set.

## The cubic and its phases

Let $d_0,d_1,\ldots,d_k$ be positive cube-free integers greater than one, with $\mathbb Q(\sqrt[3]{d_0})\ne\mathbb Q(\sqrt[3]{d_i})$ for $i\ge1$. Choose $U>2$ and $V_i>4$ to be the generators greater than one of the positive units in the orders $\mathbb Z[\sqrt[3]{d_0}]$ and $\mathbb Z[\sqrt[3]{d_i}]$, respectively. Comparator fields may repeat. Put $a=\log U$, $b_i=\log V_i$, $\alpha_i=a/b_i$, and $\alpha=(\alpha_1,\ldots,\alpha_k)$.

Use one anchor norm block of type $d_0$, one comparator norm block of type $d_i$ for each $i$, and $\ell_i\ge1$ further norm blocks of type $d_0$ for each $i$. A block is the three nonnegative coefficients of an algebraic integer in the indicated power basis, with constant coefficient at least one. Denote the constant coefficients of the anchor, comparator, and further blocks by $X,Y_i,Z_{i,j}$. Minimize the sum of their norms subject to the rational linear inequalities
$$
2Y_i\ge X,\qquad |X-Y_i|\le Z_{i,j}\le X \quad(1\le j\le\ell_i),
 \qquad 0\le v\le X
$$
with one more integer $v$. Write $m=\sum_i\ell_i$ and let $N(H)$ count the minimizers in the origin box of sup radius $H$. The recession rank is $1+3(1+k+m)$. For strict feasibility of the homogeneous constraints, take all constant coefficients $X=Y_i=2,\ Z_{i,j}=v=1$, and all other coefficients positive. The identities give minimum $1+k+m$ since each norm is a positive integer.

Let $X_n,Y^{(i)}_h$ be the constant coefficients of $U^n,V_i^h$ for nonnegative indices. Put $u_n=n\alpha\bmod\mathbb Z^k$, with coordinates represented in $[-1/2,1/2)$, and use the rotation group and its probability measure
$$
G=\overline{\{u_n:n\in\mathbb Z\}}\subset\mathbb T^k,\qquad \mu=\text{Haar probability on }G .
$$
For a phase $u=(u_1,\ldots,u_k)$, set $r_i(u_i)=e^{-b_i u_i}$ and define
$$
K_i(u_i)=
\begin{cases}
1+\lfloor-\log |1-r_i(u_i)|/a\rfloor ,
  &u_i\ne0,\quad 1/2<r_i(u_i)<2,\\
0,&\text{otherwise}.
\end{cases}
$$
The functions used for the aggregate count are
$$
k_*(u)=\prod_i K_i(u_i)^{\ell_i},\qquad
\tau(u)=\max(0,-b_1u_1,\ldots,-b_ku_k),\qquad
A(u)=\sum_{j\ge1}U^{-j}k_*(u-j\alpha),\qquad
\bar k=\int_G k_*\,d\mu .
$$
Whenever $k_*(u)>0$, one has $0\le\tau(u)\le\log 2<a$. In expressions involving $\tau$, set $\tau=0$ at phases where $k_*=0$; its value there leaves the counts and laws unchanged. The assigned value $K_i(0)=0$ defines a two-sided orbit expansion at the identity. Each coordinate marginal of $\mu$ is uniform, so this assignment has measure zero.

## The count at every radius

For $n$ large, define $h_i(n)=\lfloor n\alpha_i+1/2\rfloor$ and
$$
h_n=\max\bigl(X_n,Y^{(1)}_{h_1(n)},\ldots,Y^{(k)}_{h_k(n)}\bigr).
$$
The contribution from anchor exponent $n$ is exactly
$$
  (X_n+1)k_*(u_n)\mathbf 1_{\{H\ge h_n\}}. \tag{1}
$$
In particular, uniformly for $X_n\le H<X_{n+1}$, including integer endpoints,
$$
\boxed{\displaystyle
 N(H)=\frac{U^n}{3}\bigl(A(u_n)+\mathbf 1_{\{H\ge h_n\}}k_*(u_n)\bigr)
 +\sum_{i=1}^{n-1} k_*(u_i)+\mathbf 1_{\{H\ge h_n\}}k_*(u_n)+O(1).
} \tag{2}
$$
The last two terms preceding $O(1)$ can be combined as $n\bar k+o(n)$. This formulation permits arbitrary relations among the phases.

### Unit and endpoint proof

For a positive unit in the order of a pure cubic field, its real value $R>0$ and its two conjugates satisfy $|R'|=|R''|=R^{-1/2}$. Fourier inversion gives
$$
|3c_j d^{j/3}-R|\le 2 R^{-1/2}\quad (j=0,1,2). \tag{3}
$$
For $R\ge1$, the lower bound implies $c_j\ge0$ by integrality, and the reduction of the norm modulo $d$ gives $c_0\ge1$. Feasibility also gives $R\ge1$. Dirichlet's unit theorem for an order in a field of signature $(1,1)$ therefore gives precisely the nonnegative powers of its positive generator. The largest coordinate is eventually its constant coefficient, and the constant coefficients increase strictly at all sufficiently large indices.

Each anchor field and comparator field intersect in $\mathbb Q$. A nonzero power of either unit is irrational since it has norm one and is positive with magnitude different from one. Thus each $\alpha_i$ is irrational. The linear-forms theorem of [Baker and Wüstholz](https://doi.org/10.1515/crll.1993.442.19) supplies
$$
 \|n\alpha_i\|\gg (1+|n|)^{-B}\qquad(n\ne0). \tag{4}
$$
If the comparator contributes, $\tfrac12 X_n\le Y^{(i)}_h\le2X_n$. By (3) and $b_i>2\log 2$, this forces $h=h_i(n)$ for large $n$. The candidate further exponents are $n-j,\ j\ge0$. By (4) their test $X_{n-j}\ge |X_n-Y^{(i)}_{h_i(n)}|$ can only succeed for $j=O(\log n)$.

In this range the leading comparisons are between $r_i(u_{n,i})=V_i^{h_i(n)}/U^n$ and $1/2,2,1\pm U^{-j}$, using the positive values in this list. These are unequal since an equality gives $V_i^{h_i(n)}$ in the anchor field and $h_i(n)>0$. The degrees of the comparison values are bounded and their logarithmic heights are $O(1+j)$. Baker–Wüstholz gives a gap at least $\exp[-C(1+\log n)^2]$. The coefficient corrections in (3) are $O(e^{-an})$ after forming the relevant ratios, so all these tests agree with the leading ones. The lower gate $\tfrac12X_n\le Y^{(i)}_h$ and the available choices for each $Z_{i,j}$ now give $K_i$. The height test is exactly $H\ge h_n$, since every other coordinate is bounded by its own block's constant coefficient for large $n$. This proves (1).

If a layer contributes, its height is at most $2X_n<X_{n+1}$ for $n$ large. Every earlier layer therefore fits in the interval of (2). In summing (1), replace $X_i$ by $U^i/3$. The errors have bounded sum by (3), (4), and $K_i(u_{n,i})=O(1+\log(1+|n|))$. Extending the exponentially weighted past to negative indices adds $O(1)$ to the unnormalized count. The $+1$ in $X_i+1$ supplies the explicit unweighted sum. Its asymptotic follows from the averaging argument below.

## Joint logarithmic law

For each nonempty subset $S\subseteq\{1,\ldots,k\}$, let $N_S(H)$ be the count when only the comparators in $S$ and their further blocks are present. Write $k_S,A_S,\tau_S,h_{S,n}$ for the same definitions restricted to $S$, with the same anchor. All these counts jointly converge under $dH/H$ on $[1,e^L]$ as $L\to\infty$, after dividing each by $H$, to the vector
$$
P_S(u,t)=e^{-t}\left(A_S(u)+\mathbf 1_{\{t\ge\tau_S(u)\}} k_S(u)\right),
\qquad u\sim\mu,\quad t\sim\operatorname{Unif}[0,a),\quad u\perp t. \tag{5}
$$
The same statement holds for any finite list of multiplicities on these subsets. All mixed moments with nonnegative real powers converge. For example, for moment powers $p_S\ge0$ with $p=\sum_S p_S>0$, partition $[0,a]$ at the finitely many $\tau_S(u)$. On a resulting interval $(t_j,t_{j+1})$, put $L_{S,j}=A_S(u)+\mathbf 1_{\{t_j\ge\tau_S(u)\}}k_S(u)$. The mixed moment is
$$
 \frac{1}{ap}\int_G\sum_j (e^{-pt_j}-e^{-pt_{j+1}})
                  \prod_S L_{S,j}^{p_S}\,d\mu(u).
$$
A power with exponent zero is interpreted as one. The joint upper-orthant probabilities likewise follow by integrating over these intervals their intersections with $t<\min_S\log(L_{S,j}/x_S)$ for thresholds $x_S>0$.

For the aggregate write $P=P_{\{1,\ldots,k\}}$, $B=e^{-\tau}A$ and $J=e^{-\tau}k_*$. The marginal is absolutely continuous and has
$$
\begin{aligned}
\mathbb E P &=\frac{1}{a}\int_G e^{-\tau} k_*\,d\mu,\\
f_P(x)&=\frac{1}{ax}\int_G \mathbf 1_{\{B<x<B+J\}}\,d\mu
 \quad \text{for a.e. }x>0,\\
\Pr(P>x)&=\frac1a\int_G
     \left(\log^+\frac{B+J}{x}-\log^+\frac{B}{x}\right)d\mu(u)
 \quad (x>0). \tag{6}
\end{aligned}
$$
Here $\log^+ v=\max(0,\log v)$ with value zero at $v=0$. The same formulas hold for each $P_S$ with the corresponding functions. Equation (6) gives the exact tail integral for any dependency pattern.

### Averaging and moment proof

By the definition of $G$, a character restricted from $\mathbb T^k$ either restricts to the trivial character or its average along $u_n$ tends to zero by summing a geometric progression. By the character criterion the orbit is equidistributed on $G$. All discontinuities of a capped $K_i$, of its translates, or of the jump indicator at a fixed $t$ with an active jump, lie in a finite union of coordinate level sets. Each such set is $\mu$-null by uniformity of each marginal. This proves averaging for bounded continuous tests with finitely many capped terms.

To remove the caps, every fixed marginal $K_i(u_{n,i})$ has bounded mean of every positive power. Indeed (4) and the Erdős–Turán inequality give power-saving one-dimensional discrepancy. For a fixed power $p>0$ cap the function at $C\log(2N)$, which is exact for $|n|\le 2N$ if $C$ is large. The capped power has total variation $O((\log(2N))^p)$ on the two active arcs, and its Haar mean stays bounded since $K_i$ has an exponential tail. Hölder's inequality gives uniform power bounds also for products of $K_i$, for these sampled points and for Haar measure. A fixed cap can now be removed uniformly in mean by a larger power bound. For the past series, summable weights and the same bounds control the terms $j\le N$ in averages of $u_n-j\alpha$, $1\le n\le N$. For $j>N$, the pointwise logarithmic bound from (4) and the geometric weights make the sample tail vanish as $N\to\infty$. These arguments also give $L^p(\mu)$ convergence of each $A_S$, for every finite $p>0$, and the average $\bar k$ in (2).

In log time write $\log H=na-\log3+t$. Replacing the true left and right endpoints and the integer jump by their leading positions changes a total length $O(1)$ across all layers, by (3). Off these discrepancies the normalized count differs from (5) at $u_n$ by $O(n(1+\log n)^m e^{-an})$. The preceding equidistribution argument for capped finite sums, followed by removal of the caps and tails, proves weak convergence for the vector. A larger power moment gives uniform integrability for each mixed moment. On the endpoint discrepancies the same bounded mean power estimates apply, since (1) bounds the entire count on each full layer. This also proves convergence of moments for the actual radii.

For (6) change variables on the two decreasing exponential arcs of (5). Their endpoints are $A,B$ and $B+J,A(u+\alpha)$, respectively, and $A(u+\alpha)=(A(u)+k_*(u))/U$. The first and last endpoints cancel upon integrating over $G$, by Haar invariance. This gives the density and then the tail. Direct integration in $t$ gives the stated mean. Positivity of $A$ uniformly where it is defined follows by choosing a relatively open subset of $G$ on which all $K_i\ge1$: take a small neighborhood of zero and remove the finitely many coordinate-zero slices. These slices are null and the neighborhood has positive Haar measure. The backward rotation orbits hit that open subset in bounded time uniformly by compactness and minimality of the rotation on $G$.

## Extremal radii

Let $c=\operatorname{ess\,inf}P$ and define the compact set $E$ of all subsequential limits of
$$
\gamma(n)=\left(\frac{-\log\|n\alpha_i\|}{\log n}\right)_{i=1}^k,\qquad n\ge2.
$$
Then $0<c<\infty$. The finite accumulation values of $N(H)/H$ are exactly $[c,\infty)$, for either integer or real radii. The accumulation set of $N(H)/(H(\log\log H)^m)$ is $[0,C]$, with
$$
\boxed{\displaystyle
 C=\max_{\gamma\in E}\prod_{i=1}^k\left(\frac{\gamma_i}{a}\right)^{\ell_i}
 \ \ge\ a^{-m}\prod_i(\ell_i/m)^{\ell_i}.
} \tag{7}
$$
Thus every factor in the maximum uses the same sequence of anchor indices. If the ratios obey $\prod_i\|n\alpha_i\|\gg_\epsilon n^{-1-\epsilon}$ for every $\epsilon>0$, equality holds in the lower bound in (7). If all comparators are identical, the formula instead reads $C=(\omega/a)^m$, where $\omega=\limsup_n-\log\|n\alpha_1\|/\log n$.

### Proof of the extremal coefficients

For $0<\|u_i\|\le1/2$ we have $K_i(u_i)=a^{-1}\log(1/\|u_i\|)+O(1)$, uniformly also on the inactive arcs where the logarithm is bounded. Consequently $k_*(u_n)/(\log n)^m=\prod_i(\gamma_i(n)/a)^{\ell_i}+o(1)$, with all the factors uniformly bounded by (4).

Fix a positive integer $D$ and let $d_D=\min_{1\le h\le D}\|h\alpha_1\|>0$. Among $n,n-1,\ldots,n-D$ at most one first coordinate has distance less than $d_D/3$ from zero. At the other indices the first factor is bounded in terms of $D$, so the normalized product is $O_D((\log n)^{-\ell_1})$. By (2), $U^n/(3H)\le1+o(1)$ and the only relevant one of the first $D+1$ terms is bounded by the maximum in (7), up to $o(1)$. The remaining weighted terms have normalized total $O(U^{-D})$ by (4). Conversely pick a subsequence realizing the maximum. The maximum is positive by the weighted pigeonhole estimate below, so all its coordinates are positive. The current layer is active and $3h_n/U^n\to1$, so $H=h_n$ attains its contribution. Letting $D\to\infty$ proves the limsup.

For weights $\beta_i\ge0$ with $\sum\beta_i=1$, split $[0,1)^k$ into $\prod_i\lfloor Q^{\beta_i}\rfloor\le Q$ boxes and compare $Q+1$ multiples of $\alpha$. The difference $n$ of two sample indices satisfies $\|n\alpha_i\|\ll Q^{-\beta_i}\ll n^{-\beta_i}$. As $Q\to\infty$ these $n$ are unbounded because at least one weight is positive and its ratio is irrational. Compactness gives $\gamma\in E$ coordinatewise at least $\beta$. Choosing $\beta_i=\ell_i/m$ gives (7). Under the stated multiplicative lower bound each $\gamma\in E$ has sum at most one. Weighted arithmetic–geometric mean then gives equality with the lower bound.

### Proof of the lower envelope and accumulation sets

The joint law shows $\liminf N(H)/H\le c$. For the opposite bound fix $X_n\le H<X_{n+1}$ and perturb $u_n$ in $G$ by at most $\eta=e^{-\sqrt n}$ in every coordinate. All $K_i$ on the retained orbit points $u_n-j\alpha$ for $0\le j\le n/2$ stay fixed. This follows from (4), from the threshold gaps in the proof of (1), and from the open zero neighborhood at each coordinate branch cut. The Haar measure of this neighborhood is at least $c_G\eta^{\dim G}$, since a closed subgroup of a finite torus is a finite union of translates of a subtorus.

There is a positive-length interval of times $t\in[0,a)$ within $O(\eta)$ of $\log(3H)-na$ on which the current summand of (5), before multiplying by $e^{-t}$, is at most its actual counterpart throughout the neighborhood. If the active jump is still to come, then $\tau(u_n)>0$ and $\tau(u_n)\gg n^{-B}$ by (4), since in that case some $Y^{(i)}_{h_i(n)}>X_n$. Move to just below the jump if necessary. The actual and ideal elapsed times differ by $O(e^{-an})$ at the endpoints, so clamping into $[0,a)$ also permits this choice. The past beyond $j=n/2$ has conditional mean $O(U^{-n/2}\eta^{-\dim G})$ on the neighborhood, by its global $L^1$ bound. On a set of positive measure it is $o(1)$. Perturbing $t$ affects the retained sum by $O(\eta(1+\log n)^m)$. This gives a set of positive $\mu\,dt$ measure with $P\le N(H)/H+o(1)$ uniformly in $H$, proving $\liminf N(H)/H=c$.

Uniform positivity was proved after (6), and finiteness follows from the first moment. The lower limit and the two upper limits are the same at integer radii since $N(H)=N(\lfloor H\rfloor)$ and (2) gives $N(H)/H=O((1+\log\log H)^m)$. For the normalized sequence with the additional $(\log\log H)^m$ divisor the lower limit is zero, using radii with $N(H)/H$ bounded. For either normalization the downward steps between successive integer radii tend to zero, since the numerator is nondecreasing and the denominators' successive ratios are $1+O(1/H)$. Each sequence crosses every level strictly between its lower and upper limits downwards infinitely often. The accumulation assertions follow.

## Tail on the full torus

Suppose $G=\mathbb T^k$. Write $q=U^{-1}$, $r=k-1$, and set
$$
A_0=A(0),\qquad D_\ell=\prod_i\ell_i^{\ell_i},\qquad
s=\left(\frac{x-A_0}{D_\ell}\right)^{1/m},\quad
\delta=\lfloor ms\rfloor+1-ms,\qquad
c_i=\frac{2(U-1)}{b_i}.
$$
As $x\to\infty$, uniformly through integral $ms$,
$$
\boxed{\displaystyle
\Pr(P>x)=
 \frac{\prod_i c_i}{a}\sqrt{\frac{\prod_i\ell_i}{m}}\,
 \frac{(2\pi)^{r/2}}{\Gamma(r/2+2)}\,
 s^{\,r/2-1} e^{-ams}
 \left[\sum_{j=0}^\infty q^{\delta+j}(\delta+j)^{\,r/2+1}\right]
 \left(1+O(s^{-1/2})\right).
} \tag{8}
$$
The bracket extends continuously across $\delta=0,1$, is bounded away from zero, and is nonconstant. For $k=1$, the error improves to $O(s^{-1})$ and (8) is the [single-comparator asymptotic](../peaks.md#exact-tail-including-the-periodic-factor). For $k=2,\ell_1=\ell_2=1$, the factor outside the oscillation is a constant times $(x-A_0)^{-1/4}\exp(-2a\sqrt{x-A_0})$.

### Reduction to an integer sum

For uniform $w\in\mathbb T$ and $j\ge2$, the superlevel length for an individual comparator is exactly
$$
 \Pr(K_i(w)\ge j)=\frac1{b_i}
       \log\frac{1+U^{1-j}}{1-U^{1-j}}.
$$
Here $U>2$ and $b_i>2\log2$ keep both ends of the superlevel interval inside the active range. Thus $\Pr(K_i=j)=c_i e^{-aj}+O(e^{-3aj})$. Full-torus Haar measure makes these marginals independent within one phase. The phases at different times in the past series remain translates of the same phase.

Weighted arithmetic–geometric mean gives $\sum_i j_i\ge m(z/D_\ell)^{1/m}$ when $\prod_i j_i^{\ell_i}\ge z>0$. Counting integer compositions at each value of the sum gives
$$
 \Pr(k_*>z)\ll \bigl(1+z^{(k-1)/m}\bigr)
                    \exp[-am(z/D_\ell)^{1/m}]. \tag{9}
$$
For this proof use $s_0=(x/D_\ell)^{1/m}$. Choose a small $\theta>0$ and a constant $\sigma>1$ such that $\lambda=\sigma^m/(U^{1-\theta}-1)<1$, possible since $U>2$. If $k_*(u-j\alpha)\le \sigma^m x U^{\theta j}$ for every $j\ge1$, then $A(u)\le\lambda x$. By (9) applied to the translates and a union bound, $\Pr(A>\lambda x)\ll e^{-(am+\epsilon)s_0}$ for some $\epsilon>0$.

Let $I=\{\max_i\|u_i\|< e^{-c s_0}\}$ with $c>0$ small. Outside $I$, some $K_i\le (c/a)s_0+O(1)$. For any fixed $M>m$, choosing $c$ small forces $k_*<(1-\lambda)x$ if also $\sum K_i\le M s_0$. Indeed the product is bounded by the $\ell_i$-th power of the small coordinate times $(M s_0)^{m-\ell_i}$. The probability $\Pr(\sum K_i>M s_0)$ is $O((1+s_0^{k-1})e^{-a M s_0})$ by the same composition bound (allowing zero coordinates). This shows that the upper-tail integral in (6) outside $I$ and the second logarithm on the entire torus are exponentially smaller than $e^{-am s_0}$. To pass from probability to the logarithm integrals, use Hölder with a sufficiently large fixed moment of $A+k_*$.

On $I$ the first $\lfloor s_0^2\rfloor$ past terms agree with the terms at $u=0$ for large $s_0$. For a past shift indexed by $j>0$, apply (4) to $-j\alpha_i$ and the threshold estimates to the leading ratios $V_i^{h_i(-j)} U^j$. If the rounded comparator exponent is nonzero, equality at a positive threshold is ruled out by the field intersection. If it is zero, the ratio is at least $U>2$; the phase is inactive and stays inactive under the perturbation. Only $O(\log(2+j))$ thresholds can matter by (4), while the gaps are at least $\exp[-C(1+\log(2+j))^2]$. The remaining past terms differ in integrated absolute value by $O(e^{-a s_0^2/2})$, using the global mean and the logarithmic bound on the orbit at zero. Since $v\mapsto\log^+(v/x)$ is $1/x$-Lipschitz on $v\ge0$, we may use $A_0$ in place of $A(u)$ on $I$. Now removing $e^{-\tau}$ costs at most $O(e^{-c s_0})\Pr(k_*+A_0>x)$, exponentially smaller than the main term by (9). The crude product bound outside $I$ still applies with threshold $x-A_0$, so the simplified integral can be extended to the full torus.

We obtain the following integer sum with exponentially small absolute error for some $\epsilon'>0$:
$$
\Pr(P>x)=\frac{\prod_i c_i}{a}
 \sum_{\mathbf j\in\mathbb Z_{\ge1}^k}
 e^{-a\sum_i j_i}\log^+\frac{\prod_i j_i^{\ell_i}+A_0}{x}
 + O(e^{-(am+\epsilon')s}). \tag{10}
$$
In replacing the exact masses by $c_i e^{-a j_i}$, restrict first to $\sum j_i\le M s_0$ for fixed $M>m$. If the logarithm is positive then every $j_i\gg s_0$, since their product of powers exceeds $x-A_0$. The mass replacement has exponentially small relative error there. The complement costs an exponentially small absolute error by the composition bound and the logarithmic weight. Finally $s_0-s=O(s_0^{1-m})$ is bounded, which preserves the exponential saving.

### Evaluation of the integer sum

For $p\ge x-A_0=D_\ell s^m$, the weight $\log((p+A_0)/x)$ equals $\log(p/(D_\ell s^m))(1+O(s^{-m}))$, by integrating its derivative after writing $p=e^v$. The two weights have the same positive region. Partition (10) by $N=\sum_i j_i$; a positive term requires $D=N-ms>0$. For $0<D\le B\log s$, set $v_i=j_i-\ell_i N/m$, so $\sum v_i=0$. The continuous maximum of $\sum_i\ell_i\log j_i$ on this slice is at $j_i=\ell_i N/m$. The Hessian of the log sum gives a loss at least $c\sum_i v_i^2/s^2$ everywhere in the positive simplex since $j_i\le N=O(s)$. Thus a positive weight, or a positive value of the quadratic approximation below, requires $\|v\|\ll\sqrt{s(1+D)}$.

On that region Taylor expansion gives the positive part of the log weight as
$$
 \frac{1}{s}\left(D-\frac12 Q\!\left(\frac{v}{\sqrt s}\right)\right)_+
      +O\bigl(s^{-3/2}(1+D)^C\bigr),\qquad Q(z)=\sum_i\frac{z_i^2}{\ell_i}.
$$
This uses $m\log(N/(ms))=D/s+O(D^2/s^2)$, cancellation of the linear term in $v$, and the Lipschitz property of the positive part. Outside that region both weights vanish. The admissible $v$ form a translate of the lattice $\mathbb Z^k\cap\{\sum v_i=0\}$, of covolume $\sqrt{k}$ in its $r$-dimensional hyperplane. For large $s$ the whole bounded region used above has $j_i\ge1$ automatically. Integrating the Lipschitz quadratic positive part over the scaled lattice cells gives a Riemann sum error $O(s^{r/2-3/2}(1+D)^C)$ after the factor $1/s$. Indeed the active region has radius $O(\sqrt{1+D})$ in scaled coordinates and the cell diameter is $O(s^{-1/2})$. These bounds are uniform in the lattice translate. Together with the pointwise error this gives the layer sum
$$
 \frac{s^{r/2-1}}{\sqrt k}\int_{\sum z_i=0}(D-Q(z)/2)_+\,dz
      +O\bigl(s^{r/2-3/2}(1+D)^C\bigr).
$$
The determinant of $Q$ on the hyperplane is $m/(k\prod_i\ell_i)$, by the diagonal determinant times the inverse quadratic form at the unit normal $(1,\ldots,1)/\sqrt k$. Changing variables to a Euclidean ball evaluates the integral divided by $\sqrt k$ as
$$
 \sqrt{\frac{\prod_i\ell_i}{m}}\,
       \frac{(2\pi)^{r/2}}{\Gamma(r/2+2)}D^{r/2+1}.
$$
For $k=1$ the lattice and ball are zero-dimensional, and the direct one-variable logarithm expansion has an error $O(s^{-2}(1+D)^2)$.

The remaining layers $D>B\log s$ make an error below the required order by the composition bound and geometric weight, for a sufficiently large fixed $B$. Multiply the layer estimates by $e^{-aN}$ and sum over $D=\delta+j$. The polynomial errors are summable against $e^{-aD}$ uniformly in $\delta$, proving (8). The bracket has a uniform positive lower bound from the $j=1$ term. Its endpoint agreement follows by shifting the index and noting that the zero term vanishes. For nonconstancy, the Fourier coefficient of the periodic sum at integer frequency $h\ne0$ is the integral of $e^{-(a+2\pi i h)v}v^{r/2+1}$ over $v>0$, namely $\Gamma(r/2+2)/(a+2\pi i h)^{r/2+2}$, which is nonzero.

## Explicit independent comparators

Take $d_0=2,d_1=3,d_2=5$, with
$$
U=1+\sqrt[3]2+\sqrt[3]4,\quad
V_1=4+3\sqrt[3]3+2\sqrt[3]9,\quad
V_2=41+24\sqrt[3]5+14\sqrt[3]{25}.
$$
These are the positive generators. Indeed the coefficient bounds from (3) up to the displayed units are $(1,1,1),(4,3,2),(41,24,14)$, respectively. Substituting all nonnegative coefficients in these ranges into $x^3+d y^3+d^2 z^3-3dxyz=1$ leaves only the identity and the displayed unit. Each displayed unit is therefore the least one greater than one. For $\ell_1=\ell_2=1$ the original integer problem has recession rank sixteen.

Over $F=\mathbb Q(\zeta_3)$, the classes of $2,3,5$ are independent in $F^\times/(F^\times)^3$ by valuations at primes above $2,3,5$. The valuations of the corresponding rational primes are one or two, hence nonzero modulo three. Kummer theory supplies an automorphism of $F(\sqrt[3]2,\sqrt[3]3,\sqrt[3]5)$ rotating the cube root for any one of these primes and fixing the other two. Apply such an automorphism to a relation $U^{e_0}V_1^{e_1}V_2^{e_2}=1$, and compare absolute values with the original. The rotated unit of real value $R>1$ acquires modulus $R^{-1/2}$ by norm one. Thus the associated $e_i=0$. This proves multiplicative independence.

By [OpenAI's complex Schanuel theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean), the rationally independent real numbers $a,b_1,b_2$ with these algebraic exponentials are algebraically independent. A rational relation $q_0+\sum_i q_i a/b_i=0$ would give a nonzero polynomial relation upon multiplying by $\prod_i b_i$. Hence $1,a/b_1,a/b_2$ are rationally independent, $G=\mathbb T^2$, and (8) applies. The same argument gives arbitrarily many distinct independent comparators by using additional pure cubics for distinct rational primes $p>8$. Their positive generators exceed four, since (3) for $1\le R\le4$ and $p>8$ would force both nonconstant coefficients to vanish. The Kummer argument works for any finite set of these primes.

The [exact checks](check_joint_peaks.py) enumerate the generators, compare the integer count and the leading gate tests for the two comparators, and check both sides of the actual jump. They also compare the lattice tail sum in (10) with the oscillating expression in (8). The latter computation is numerical and supplements the proof.

The ratios in this construction are $a/b_i$ with one common numerator, because there is one anchor layer at each radius. The [Gemini scan](../../../../research/cubic-transfers/Gemini-Beyond-Incrementalism-2026-12-25.tex#L464-L480) uses the ratios with common denominator $\log V_2$. In the corresponding common-numerator construction with the type-5 unit as anchor, the type-2 comparator has $\log U<2\log2$. Its comparison interval can meet two exponents, so the nearest-exponent proof needs a different anchor or a different gate. A finite scan of $1/(n\prod_i\|n\alpha_i\|)$ also measures a different quantity from the product of integer interval lengths. It gives neither the limiting power nor the constant (7). Schanuel here gives the full cyclic closure and hence the coefficient in the distribution tail. A sharp multiplicative approximation bound for these ratios, needed to specialize (7) to a numerical constant, remains open in this argument. The [rational adelic product theorem in Paper 30](../../../30-Adelic-Linear-Forms-in-Logarithms-and-k-Free-Polynomial-Sieves/Adelic-Linear-Forms-in-Logarithms-and-k-Free-Polynomial-Sieves.tex#L482-L502) gives a simultaneous bound for $q\log a_i$ with $a_i$ positive rationals. The ratios of unit logarithms here do not have its input form.

For a check on the role of field count, one comparator and $m$ copies of the anchor already give peaks of order $(\log\log H)^m$ in the $H$-normalized count with just two distinct unit generators. Repetitions of one comparator combine by adding their $\ell_i$. More generally, if comparators repeat within groups and the distinct ratios are independent jointly with one, combine them by summing multiplicities in each group and apply (8) to the resulting distinct ratios. This keeps separate the multiplicity affecting the peak power and the number of independent phases affecting the shape of its distribution.

### Distinct fields and several orders in one field

In fact a choice of one positive unit greater than one in each of finitely many distinct pure cubic fields is always multiplicatively independent. Let $F=\mathbb Q(\zeta_3)$ and adjoin all cube roots describing the fields under consideration. The resulting Galois group over $F$ has the cube-root characters with values in $\mathbb F_3$. Distinct real cubic fields have distinct character kernels: a common kernel would give the same cubic extension of $F$, whose fixed field under complex conjugation is the same real cubic field. Thus the characters for any pair of distinct fields are linearly independent. For a positive norm-one unit of real value $R$ in one field, the function $\sigma\mapsto\log|\sigma R|$ equals $\log R$ on its character's kernel and $-\tfrac12\log R$ elsewhere. These functions for distinct fields are pairwise orthogonal in the uniform measure on the Galois group, since every pair of associated characters is uniform on $\mathbb F_3^2$. An integer product relation would give a linear relation among these nonzero orthogonal functions. This proves independence and extends the Schanuel argument to any finite set of distinct fields.

If comparator orders in the same field give different generators, group them by field $f$. Write $b_i=e_i L_f$, where $L_f$ is the log of the positive generator of the full ring of integers, $e_i$ is a positive integer, and $M_f$ is the least common multiple of the $e_i$ in that group. In the resulting parameterization of $G$, the independent uniform coordinates are $v_f\in\mathbb T$ and
$$
 u_i=(M_f/e_i)v_f \pmod 1.
$$
Indeed the relevant translation speeds on the parameter torus are $a/(M_f L_f)$, rationally independent jointly with one by the same Schanuel argument. The group map has trivial kernel since $\gcd_{i\in f}(M_f/e_i)=1$ in each group. In a neighborhood of zero all comparisons in group $f$ have exactly $b_i u_i=M_f L_f v_f$ in the chosen real representatives. The [box-section tail reduction](dependent-tail.md#the-tail-as-a-lattice-sum-of-box-sections) localizes exponentially to this neighborhood. Therefore the full asymptotic (8) holds after replacing the $b_i,\ell_i$ by the group data $M_f L_f,\ \sum_{i\in f}\ell_i$. In this formula $A_0$ is still the past contribution for the original family. Grouping here preserves the large-tail formula even when the different orders produce different counts away from these near-coincidences.

For a dependent example with different speeds, take the two comparator orders of types $5$ and $25$. In the type-5 basis $1,\rho,\rho^2$, $\rho=\sqrt[3]5$, the type-25 order is $\mathbb Z+5\mathbb Z\rho+\mathbb Z\rho^2$. Modulo five the type-5 generator is $1+4\rho+4\rho^2$ and $\rho^3=0$. The coefficient of $\rho$ in its $j$-th power is $4j\bmod 5$. Thus the type-25 positive generator is $V_2^5$. The phase closure for these two comparators is the circle $u=(5v,v)$, and the tail uses one effective field with $b'=5\log V_2$ and exponent $\ell_1+\ell_2$, with the actual $A_0$ of the two-clock family.
