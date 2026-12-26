# How often the rank-ten peaks occur

26 December 2026 · [The original example](Infinity-and-Finite-Search.tex#L2906-L2995)

## The law

Let $U=1+\sqrt[3]2+\sqrt[3]4$, $V=4+3\sqrt[3]3+2\sqrt[3]9$ and put
$$
 a=\log U,\qquad b=\log V,\qquad \alpha=a/b,\qquad
 \omega=\limsup_{n\to\infty}
         \frac{-\log\|n\alpha\|_{\mathbb R/\mathbb Z}}{\log n}.
$$
Thus $\omega$ is the irrationality exponent of $\alpha$ minus one.
It lies in $[1,\infty)$ by continued fractions and Baker–Wüstholz.
We leave its exact numerical value open.

Let $N_\ell(H)$ count the minimizers of the following rational cubic
in the origin box of sup radius $H$, where $\ell\ge1$ is fixed.
Take one norm block of type 2, one of type 3, and $\ell$ further
blocks of type 2. A block of type $d$ consists of the three
nonnegative integral coefficients of an element of
$\mathbb Z[\sqrt[3]d]$, with constant coefficient at least one.
Minimize the sum of the norms subject to
$$
        2Y\ge X,\qquad |X-Y|\le Z_i\le X\quad(1\le i\le\ell),
                  \qquad 0\le j\le X ,
$$
where $X,Y,Z_i$ are the successive constant coefficients and $j$
is one more integer. The first example $\ell=1$ has recession rank
ten. In general the rank is $7+3\ell$ by strict feasibility.

**Theorem 1.** The normalized counts $N_\ell(H)/H$ have a limiting
probability distribution $\mathcal D_\ell$ for logarithmic measure
$dH/H$. The convergence holds for every positive moment. For bounded
Lipschitz tests the error on $1\le H\le e^L$ is $O(L^{-c})$ for
some $c>0$ depending only on the two units, with constants allowed
to depend on $\ell$ and the test. The law is absolutely continuous.
Its mean is
$$
 \boxed{\displaystyle
 \frac{1}{a}\int_{-1/2}^{1/2} K(u)^\ell e^{-\tau(u)}\,du .}
$$
Here and below take $u$ modulo one in $[-1/2,1/2)$ and put
$$
 r(u)=e^{-bu},\qquad \tau(u)=\max(0,-bu),\qquad
 K(u)=\mathbf1_{\{1/2<r(u)<2\}}
 \left(1+\left\lfloor\frac{-\log|1-r(u)|}{a}\right\rfloor\right)
 \quad(u\ne0),\qquad K(0)=0.
$$
At $u=0$ this convention discards the fictitious zeroth term in
a two-sided expansion. It does not affect integrals.

**Theorem 2.** Put $c_\ell=\operatorname{ess\,inf}\mathcal D_\ell$.
Then $0<c_\ell<\infty$. The complete set of finite accumulation
values of $N_\ell(H)/H$ is $[c_\ell,\infty)$, also for integer
radii, and
$$
 \boxed{\displaystyle
 \limsup_{H\to\infty}\frac{N_\ell(H)}{H(\log\log H)^\ell}
              =\left(\frac{\omega}{a}\right)^\ell .}
$$
[Theorem 3](#exact-tail-including-the-periodic-factor) gives
the exact tail of $\mathcal D_\ell$ including the oscillating
factor. The distribution tail and the extremal subsequence use
different arithmetic data.

## From units to a single moving cutoff

Each norm is a positive integer. The minimum $\ell+2$ occurs at
the identities. Thus only positive units occur. For a positive
unit with real value $R\ge1$, the conjugate pair has modulus
$R^{-1/2}$. Fourier inversion gives for each coefficient $c_i$
in the power basis
$$
             |3c_i d^{i/3}-R|\le 2R^{-1/2}.                     \tag{1}
$$
All coefficients are nonnegative and $c_0\ne0$, since otherwise
the norm is divisible by $d$. Conversely any feasible unit has
$R\ge1$. For $1\le R\le U$ in type 2 and $1\le R\le V$ in
type 3 the coefficient bounds from (1) are respectively
$(1,1,1)$ and $(4,3,2)$. Substitution in
$c_0^3+d c_1^3+d^2 c_2^3-3d c_0c_1c_2=1$ leaves only the
identity and the displayed endpoint in each case.
Dividing an arbitrary unit with $R\ge1$ by the appropriate power
now shows these are the full progressions of feasible units.
The two cubic fields intersect in $\mathbb Q$ since 2 ramifies
only in the first. No positive power of a displayed unit is
rational by its norm and size. This proves irrationality of $\alpha$.

Let $X_n,Y_m$ denote the constant coefficients of $U^n,V^m$,
starting at exponent zero. Eventually they increase strictly
and are the largest coefficients by (1). In fact $X_0=X_1=1$
and $X_{n+1}>X_n$ for $n\ge1$ by multiplication. Put
$$
 m(n)=\lfloor n\alpha+1/2\rfloor,\quad
 u_n=n\alpha-m(n),\quad h_n=\max(X_n,Y_{m(n)}).
$$
For every sufficiently large $n$ the contribution of this
first exponent to the count is exactly
$$
              (X_n+1) K(u_n)^\ell\mathbf1_{\{H\ge h_n\}} .       \tag{2}
$$
In particular the jump location uses the actual integer
coefficients. Replacing them by their leading terms without
an endpoint rule would not give a uniform asymptotic.

Indeed only $X_n/2\le Y_m\le2X_n$ is possible. Since
$b>2\log 2$, (1) forces $m=m(n)$. For each remaining block
all candidate indices are $k=n-j,\ 0\le j\le n$ and the test
is $X_{n-j}\ge|X_n-Y_m|$. By the
[linear forms in logarithms theorem of Baker and Wüstholz](https://doi.org/10.1515/crll.1993.442.19),
$|1-r(u_n)|\gg n^{-A}$ for a fixed $A$. Therefore only
$j=O(\log n)$ can pass, and the same bound holds for the
leading-term test. In this range
$$
 \frac{Y_m}{X_n}=r(u_n)+O(e^{-an}),\qquad
 \frac{X_{n-j}}{X_n}=U^{-j}+O(e^{-an}).
$$
The comparisons with $1/2,2$ and with the positive numbers
$1\pm U^{-j}$ have gaps at least $\exp(-C(1+\log n)^2)$
for the leading ratio. Apply the same logarithm theorem to
$mb-na-\log\lambda$, with $\lambda$ any of the comparison
values. All degrees are bounded and $h(\lambda)=O(1+j)$
for logarithmic height. Equality would put $V^m$ in the
intersection of the two fields. Thus every decision coincides
with the leading-term test. Exactly $K(u_n)$ indices survive in
each block. At admitted indices all other coordinates fit at
$h_n$ for large $n$, proving (2).

## A pointwise expansion at every radius

Define
$$
 k(u)=K(u)^\ell,\quad A(u)=\sum_{j\ge1}U^{-j}k(u-j\alpha),
 \qquad \bar k=\int_{\mathbb R/\mathbb Z} k(u)\,du .
$$
This series converges in every finite $L^p$, and pointwise at every
$u_n$ for $n\in\mathbb Z$, since
$K(u_j)\ll 1+\log(1+|j|)$ by Baker–Wüstholz.
For $X_n\le H<X_{n+1}$, $n$ sufficiently large, uniformly
including all the jumps,
$$
 N_\ell(H)=\frac{U^n}{3}
 \left(A(u_n)+\mathbf1_{\{H\ge h_n\}}k(u_n)\right)
        +n\bar k+O(n^{1-c}).                                     \tag{3}
$$
In fact replacing $n\bar k$ by $\sum_{i=1}^n k(u_i)$ leaves
an $O(1+k(u_n))$ error, and restricting the last summand by
$H\ge h_n$ leaves $O(1)$.

To prove this, all earlier layers are included since $U>2$ and
an admitted $Y_m\le2X_i$. Sum (2) and use (1). The exponentially
small errors have bounded total, and extending the sum into negative
indices costs $O(1)$ after multiplication by $U^n$. Only the
summands from the $+1$ in each interval length remain.

For later use, the discrepancy of the rotation sequence $u_i$
up to $n$ is $O(n^{-\delta})$ for some $\delta>0$. Indeed
$\|j\alpha\|\gg j^{-A_1}$ with $A_1\ge1$. In the Erdős–Turán
inequality the geometric sums, divided by $n$, are
$O(j^{A_1}/n)$. Truncating at $\lfloor n^{1/(A_1+1)}\rfloor$
suffices. For a positive integer $p$, cap $K$ at $B\log(2n)$.
For $B$ sufficiently large this is exact at $u_i$, $|i|\le2n$.
The capped $p$th power has variation $O_p((B\log(2n))^p)$
by monotonicity on each active side of zero, and its integral
differs from the full one by $O_p(n^{-2})$ on increasing $B$,
since $K$ has an exponential tail. Bounded-variation discrepancy
gives the stated error with $c=\delta/2$, for every fixed $p$.
This proves (3).

## A stationary distribution from the jumps

Let $u$ be uniform on the circle and $t$ independent uniform
on $[0,a)$. The law $\mathcal D_\ell$ is exactly the law of
$$
            P(u,t)=e^{-t}\big(A(u)+
                         \mathbf1_{\{t\ge\tau(u)\}}k(u)\big).      \tag{4}
$$
All appearances of $\tau$ with a nonzero jump lie in $[0,\log2]$
and $\log2<a$. For a bounded Lipschitz function $\Phi$,
compare the log-time integral with the integrals of
$\Phi(P(u_n,t))$ on the ideal intervals
$\log H=na-\log3+t$. The actual left endpoints differ by
$O(e^{-an})$ by (1), as do the active jump times relative to
their ideal locations. These errors cost a bounded total.
Away from the discrepancies the error in the normalized value
is $O(ne^{-an})$ by (3), again summable. Two end intervals
have bounded length.

To average (4) over the sequence $u_n$, $1\le n\le N$, truncate
the series at $J=\lfloor B_1\log(2N)\rfloor$. The discarded tails
are $O(N^{-2})$ both in mean on the circle and on those sample
points, taking $B_1$ large, by the logarithmic pointwise bounds.
Cap $K$ as above. This costs $O(N^{-2})$ in mean and nothing
at the sample points in the retained terms. For each $t$ the
variation of this truncated expression as a function of $u$
is $O((\log(2N))^\ell)$, since the translates have summable
weights and the indicator cuts only a bounded number of intervals.
Composing with $\Phi$ multiplies this bound by its Lipschitz
constant. Apply the discrepancy bound, integrate and divide
by elapsed time. This gives the stated rate.

For each integer $p\ge1$ the sample averages of $P(u_n,t)^p$
are bounded uniformly in $N,t$, by the estimates for $K^{\ell p}$
and the summable weights. Indeed the sums for $1\le j\le N$
are bounded by averaging over $|i|\le N$, and the remaining
ones decay geometrically up to logarithms. The same bounds
apply to the actual normalized counts by (3), bounding each
interval by both terms whether or not the last is admitted.
Uniform integrability from a strictly larger integer moment
now gives convergence of every positive moment. Integrating
(4) gives the mean in Theorem 1, using
$\int A=\bar k/(U-1)$.

In particular, writing $d_j=U^{1-j}$, the mean has the rapidly
convergent expression
$$
 \frac1{ab}\sum_{j\ge1}\big(j^\ell-(j-1)^\ell\big)
 \left(-\log(1-\min(d_j,1/2))+\frac{d_j}{1+d_j}\right).
$$
Expand $K^\ell$ by its superlevel sets and integrate with
$du=-dr/(br)$ on each side of $r=1$. For $\ell=1$ this is
approximately $0.5529514987$.

For $B(u)=e^{-\tau(u)}A(u)$ and $J(u)=e^{-\tau(u)}k(u)$ the
law has density, almost everywhere on $x>0$,
$$
 f_\ell(x)=\frac{1}{ax}
     \int_{\mathbb R/\mathbb Z}\mathbf1_{\{B(u)<x<B(u)+J(u)\}}\,du .\tag{5}
$$
Indeed change variables from $t$ to the value on both decreasing
arcs of (4). The first arc goes from $A(u)$ to $B(u)$ and
the second from $B(u)+J(u)$ to $A(u+\alpha)$, since
$A(u+\alpha)=(A(u)+k(u))/U$. The endpoint terms cancel on
averaging by invariance of circle measure. The lower end is
positive uniformly since every backward orbit hits an open
interval where $K\ge1$ within a fixed bounded number of steps
by compactness. This proves Theorem 1 and gives the useful identity
$$
 \Pr_{\mathcal D_\ell}(P>x)
   =\frac1a\int\left(\log^+\frac{B+J}{x}-\log^+\frac{B}{x}\right)du,
       \qquad\log^+v=\max(0,\log v).                              \tag{6}
$$

## The extremal radii

Consider (3) divided by $H(\log\log H)^\ell$. Here $\log\log H
=\log n+O(1)$ and $U^n/(3H)\le1+o(1)$. For any fixed $D$, among
$u_n,\ldots,u_{n-D}$ at most one can be closer to zero than
half the minimum spacing of the first $D+1$ rotation points.
All the other $K$ values are bounded in terms of $D$. As
$u\to0$ through nonzero values we have
$K(u)=a^{-1}\log(1/|u|)+O(1)$. Hence the first $D+1$ terms
give upper limit at most $(\omega/a)^\ell$. The remaining
contribution to this upper limit is $O(U^{-D})$ by the
logarithmic bounds. Let $D$ tend to infinity. Conversely take
$n$ realizing the limsup in the definition of $\omega$ along
a subsequence and use $H=h_n$. Then $3h_n/U^n\to1$ and the
current term alone attains the claimed upper limit.

The limiting distribution gives
$\liminf N_\ell(H)/H\le c_\ell$. A limit law by itself need
not give the reverse inequality, since a sequence of exceptional
radii could have zero logarithmic density. Here is why they
cannot lower the envelope.

Take any large $n$ and $X_n\le H<X_{n+1}$. On the interval
of phases $|u-u_n|<\eta=\exp(-\sqrt n)$ all of
$K(u-j\alpha)$ for $0\le j\le n/2$ have their sampled values.
Indeed the comparisons in the proof of (2) have gaps much
larger than $\eta$, also at each of these earlier exponents,
and only $O(\log n)$ thresholds can matter. The possible cut
at $1/2$ on the circle lies in the interior of the zero region.

One can take a positive-length interval of times $t\in[0,a)$
within $O(\eta)$ of $\log(3H)-na$ so that the current term
in (4) is no larger before scaling than its counterpart in
(3) for all these phases. The only constraint arises at an
active jump still to come. In this case $Y_{m(n)}>X_n$,
$\tau(u_n)\gg n^{-A_1}$, and the ideal elapsed time is
at most $\tau(u_n)+O(e^{-an})$. Move back by $O(\eta)$ if
necessary, staying inside the interval. At either endpoint
of the interval of length $a$, (1) allows the same choice by
clamping the elapsed time into $[0,a)$.

For the earlier tail $j>n/2$ the mean over this phase interval
is $O(U^{-n/2}/\eta)$ by the global $L^1$ bound, so on a set
of positive length it is $o(1)$. Multiplication by $e^{-t}$
changes the retained sum by $O(\eta(1+\log n)^\ell)$ compared
to the actual elapsed time. Thus a set of positive measure
in (4) takes values at most $N_\ell(H)/H+o(1)$, uniformly in
$H$. This proves the lower bound. Finiteness follows from
the first moment and positivity was proved after (5).

Finally the integer-radius sequence is unbounded and has
the same lower limit as the real-radius sequence by (3)
and integrality. Its downward steps have size at most the
previous value divided by the new radius by monotonicity of
$N_\ell$. They tend to zero. Crossing any fixed level above
the lower limit downwards infinitely often proves the
accumulation assertion in Theorem 2.

## Exact tail including the periodic factor

**Theorem 3.** Define
$$
 A_*=A(0)=\sum_{j\ge1}U^{-j}K(-j\alpha)^\ell,\qquad
 y=(x-A_*)^{1/\ell},\qquad d=\lfloor y\rfloor+1-y,\qquad q=U^{-1}.
$$
As $x\to\infty$ the tail is
$$
 \boxed{\displaystyle
 \Pr_{\mathcal D_\ell}(P>x)=
 \frac{2(U-1)\ell}{ab}\frac{e^{-ay}}{y}\,
 e^{-ad}\left(\frac{d}{1-q}+\frac{q}{(1-q)^2}\right)
 \big(1+O(1/y)\big).}                                             \tag{7}
$$
The estimate is uniform across integer $y$. The factor in $d$
agrees at $d=0,1$ but is nonconstant in between.

Write $s=x^{1/\ell}$. For $j\ge2$ the exact measure of $K\ge j$ is
$$
          \frac{1}{b}\log\frac{1+U^{1-j}}{1-U^{1-j}},
$$
since $U>2$ and $b>2\log2$. Hence
$\Pr(K=j)=2(U-1)e^{-aj}/b+O(e^{-3aj})$.

The previous terms cannot by themselves account for a comparable
tail. Choose $\sigma>1$ so close to one that
$\sigma^\ell/(U^{3/4}-1)<1$. If every
$K(u-j\alpha)\le \sigma s U^{j/(4\ell)}$ for $j\ge1$,
then $A(u)\le \lambda x$ with fixed $\lambda<1$.
The union bound from the exact measure gives
$$
                \Pr(A>\lambda x)=O(e^{-(a+\epsilon)s})
$$
for some $\epsilon>0$. Take a small $c_0>0$ such that
$\lambda+(c_0/a)^\ell<1$. Outside $I=\{|u|<e^{-c_0s}\}$
we have $K(u)\le c_0s/a+O(1)$. Both terms of (6) there
therefore have integral $O(e^{-(a+\epsilon')s})$ for some
$\epsilon'>0$, using Hölder with a sufficiently large moment.
The second term is negligible even on the whole circle.

On $I$ the first $\lfloor s^2\rfloor$ terms of $A$ coincide
with those of $A_*$ for all sufficiently large $s$. In fact
the same logarithm estimates as in (2), now with negative
indices, separate every relevant threshold and zero by
$\gg\exp(-C(1+\log s)^2)$. Equality at a comparison with
$1/2,2,1\pm U^{-h}$ is impossible for the same field reason
when the nearest second exponent is nonzero. When that exponent
is zero the negative first index gives ratio at least $U>2$.
The branch cut of the circle has an open neighborhood with
$K=0$.

The integrated absolute error from replacing the rest by the
corresponding tail of $A_*$ is $O(e^{-as^2/2})$ by summability
and the pointwise logarithmic estimates at the origin. The
function $v\mapsto\log^+(v/x)$ is $1/x$-Lipschitz on the positive
axis. After that replacement a positive contribution requires
$K>y=s-O(1)$, which implies $|u|\ll e^{-as}$. Thus removing
$e^{-\tau}$ costs $O(e^{-2as})$ in the integral and we may
extend the simplified expression from $I$ to the whole circle.
Equation (6) gives
$$
 \Pr(P>x)=\frac{2(U-1)}{ab}
   \sum_{j>y} e^{-aj}\log\frac{j^\ell+A_*}{y^\ell+A_*}
                    +O(e^{-(a+\epsilon'')s})
$$
for a fixed $\epsilon''>0$. For $j=y+d+i$ with $i\ge0$ the
logarithm is $\ell(d+i)/y+O((1+i)^2/y^2)$, uniformly by
bounding the first two derivatives on $[y,\infty)$.
Summing the geometric series and its first moment proves (7).
The bracket in (7) stays bounded away from zero.

## Scope and checks

[check_peaks.py](check_peaks.py) checks the unit enumeration,
the jump counts against integer boxes, the separate effect of
the interval endpoint, and numerical identities for the law.
The number-theoretic claims about all sufficiently late powers
use (1) and the stated logarithm estimates. Neither a numerical
estimate of $\omega$ nor a statistical independence assumption
enters the argument. The translates in $A$ use one and the same
phase.

These theorems apply to the family above in every indicated
rank. For a general bounded-below cubic the
[unit and interval decomposition](Infinity-and-Finite-Search.tex#L2488)
may have walls involving three or more comparable growing slots.
The two-term separation estimate in (2) alone gives no control
of those cancellations.
