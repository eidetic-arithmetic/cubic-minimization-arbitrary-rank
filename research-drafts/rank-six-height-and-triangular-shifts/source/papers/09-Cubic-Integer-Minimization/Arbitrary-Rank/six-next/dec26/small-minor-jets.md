# Polynomial equations for nonzero minors on the fixed triangle

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [The six changing rows](six-changing-rows.md#one-rational-candidate) · [The full-level obstruction](../general/triangle.md#1-what-persists-at-rank-six) · [Arithmetic checks](check_small_minor_jets.py)

## A proper subset valid for all small values together

Use the [fixed integer model](fixed-jets.md#1-exclusion-at-both-edges) with $a^3=2$, $b^3=3$, $t=n-1/2$, $H=\sqrt t$ and $m=n-1$. The following ten rational quadratics are $O(H)$ at large visits with $f\le1/4$.
$$
\begin{array}{lll}
 A=XZ-2mt,&B=YV-3nt,&J=XY-tW,\\
 U=X^2-mZ,&P=Z^2-2tX,&K=ZW-2mY,\\
 D=Y^2-nV,&Q=V^2-3tY,&L=VW-3nX,\\
 S=W^2-ZV.
\end{array}
$$
Write $[R]=\max(1,|R|)$ and put
$$
       \rho=21\big((32/27)^{1/4}-1\big)=0.911184\ldots .
$$

**Theorem 1.** Fix a rational level $\ell>-3/8$, a positive rational $\epsilon$ and an effective width bound as in [the integer triangle](fixed-height.md#an-explicit-width). There is a computable proper algebraic subset of $f=\ell$ containing all sufficiently large integer visits satisfying **at least one** of
$$
\begin{aligned}
 \min_R [R]&\le n^{2/9-\epsilon},\\
 [A][B][J]&\le n^{11/9-\epsilon},\\
 \prod_R [R]&\le n^{5-\rho/2-\epsilon}.
\end{aligned}                                                     \tag{1}
$$
The minimum and the last product range over the ten readings. The bounds permit any supplied fixed positive rational multiplicative constants. At $f\le1/4$ use the finite list $-13\le36\ell\le9$ from [the level calculation](fixed-jets.md#1-exclusion-at-both-edges).

Even when every minor is nonzero, a single family of equations works for all the values in each range. For example, **at least 68,881 independent polynomials of degree at most 92 modulo the level** vanish at all sufficiently large integer visits with $[J]\le H^{1/4}$. One can impose any fixed number of vanishing tangent derivatives by increasing the degree.

[Theorem 3](#divisibility-even-when-all-ten-readings-are-large) gives additional equations from a large common divisor, independently of the sizes in (1). The theorem above gives an algebraic restriction at the actual visit. It leaves the common zero sets to be controlled, and it gives no last height when the ten readings all have order $H$. On an unrestricted open patch [the bounded polynomial theorem](../general/triangle.md#5-why-only-the-cost-remains) permits only constants modulo the level.

## Trading width for an extra polynomial equation

Write $(x,z,y,v,w)=(X/a,Z/a^2,Y/b,V/b^2,W/(ab))$ and
$$
 (x,z,y,v,w)=t\mathbf 1+u+H^{-1}(r,s,d,e,h),\qquad
                    u=(-1/3,-1/6,1/3,1/6,0).
$$
The five errors in parentheses stay bounded. In the order
$$
                         A,B,U,P,D,Q,J,K,L,S,
$$
the linear forms giving the $H$ coefficients, up to multiplication of each row by a fixed nonzero scalar, are
$$
 r+s,\quad d+e,\quad 2r-s,\quad 2s-r,\quad 2d-e,\quad 2e-d,\quad
 r+d-h,\quad s+h-d,\quad e+h-r,\quad 2h-s-e.                    \tag{2}
$$
This follows by direct multiplication. In particular the ten rows span the transverse dual space.

**Lemma 2.** Select a basis of five rows of (2), and let $R_i$ be the corresponding readings. Take rational $0\le\alpha_i\le1$ and suppose
$$
            |R_i|\ll H^{1-\alpha_i},\qquad
            \prod_{i=1}^5(3+\alpha_i)>288 .                       \tag{3}
$$
On each level in Theorem 1, the integer visits in (3) eventually satisfy a computable polynomial equation nonzero modulo $f-\ell$. For every fixed $k$ the polynomial can be chosen to vanish there along with every iterated tangent derivative of order at most $k$ from the list below.

Use local variables $\sigma=1/t$ and $\xi=(x,z,y,v,w)/t-\mathbf 1-\sigma u$. Put $v_i=\sigma^2 R_i$ in this chart. They are polynomials in $\sigma,\xi$ over $E=\mathbb Q(a,b)$ with zero constant terms and zero coefficients on $\sigma$ alone. Their linear matrix on $\xi$ is invertible by the basis choice. Thus $(\sigma,v_1,\ldots,v_5)$ are local analytic coordinates with effectively computable Taylor coefficients over $E$. Assign weights $2$ to $\sigma$ and $w_i=3+\alpha_i$ to $v_i$. Each coordinate is $O(H^{-\text{weight}})$.

The level equation $F=\sigma^3(f-\ell)$ in these coordinates has lowest weight six and coefficient $-3/8-\ell$ on $\sigma^3$. Indeed in the original chart its part of weights at most six is
$$
                        q(\xi)+(-3/8-\ell)\sigma^3 ,
$$
where $q$ is the [positive definite transverse form](fixed-mixed.md#keep-the-mixed-edge), with all $\xi_i$ of weight three. Inverting the coordinate change replaces each $\xi_i$ by a series of weight at least three and with no term linear in $\sigma$. Consequently we may eliminate $\sigma^3$ with $F$. At equal weight its replacement lowers the power of $\sigma$, since the only other terms of weight six are quadratic in the $v_i$. All other terms increase weight. The reduction through any prescribed weight terminates.

Now let $d$ denote a degree bound. For polynomials $G$ of total degree at most $d$ in the original six entries, work modulo $f-\ell$. The rational dimension is
$$
                   N_d=\binom{d+6}{6}-\binom{d+3}{6}.
$$
Set to zero the coefficients of the reduced series of $\sigma^d G$ through weight $T$. These conditions are well-defined on the quotient, since a level multiple homogenizes to a multiple of $F$. Alternatively use any fixed representatives of a rational basis. Each coefficient costs at most nine rational equations, as $[E:\mathbb Q]=9$. There are at most
$$
 M(T)=9\sum_{j=0}^2
      \#\{I\in\mathbb Z_{\ge0}^5:\ \sum_i w_i I_i\le T-2j\}       \tag{4}
$$
equations. For $T=(2+\eta)d$ the ratio $M(T)/N_d$ tends to
$$
                         \frac{9(2+\eta)^5}{\prod_i w_i}
$$
by simplex volume. At $\eta=0$ the numerator is $288$. Under (3) choose a positive rational $\eta$ with this ratio strictly below one, then increase $d$ until $M(T)<N_d$ and $\eta d>3k$. The kernel has dimension at least $N_d-M(T)$.

For a kernel member, modulo the level the local expansion of $\sigma^d G$ starts strictly above $T$. Hence $G=O(H^{-\eta d})$ there. For precision, any fixed truncation can be realized by subtracting a finite analytic multiple of $F$ and retaining an analytic remainder with the asserted weight bound. Analytic tails satisfy that bound on the shrinking box by convergence, or by the ordinary Taylor remainder after taking sufficiently many terms.

Use the tangent derivatives
$$
       f_i\partial_j-f_j\partial_i,\qquad
       f_i=\partial_i f,
$$
in the original affine variables. Each ordinary derivative increases the growth exponent in $H$ by at most two on the weighted series, allowing negative powers of $\sigma$. Indeed $\partial_i\sigma=O(\sigma^2)$ and all $\partial_i v_j$ are divisible by $\sigma$ in the local chart, since $R_j$ has degree at most two. Thus differentiating $v_j$ costs at most $w_j-2\le2$. The gradient entries of $f$ have growth exponent at most one by stationarity and the width bound, also as weighted series. Each tangent derivative therefore costs at most three and preserves the level ideal. The iterates through order $k$ still decay.

Clear the fixed rational denominators of a basis and the indicated derivative lists. On the integer grid all these readings must be zero at sufficiently large visits. A cutoff for the equations can be computed by real elimination with the width and size bounds, testing that every absolute value after clearing denominators is below one. All polynomial spaces and lists have finite rational constructions. The level is absolutely irreducible by [the leading cubic calculation](../general/triangle.md#3-the-homogeneous-calculation-at-the-nine-marks), so any nonzero class cuts it properly. This proves the lemma.

The same argument works off a prescribed level on the full real tube. Use all $\sigma$ powers in (4) and $\binom{d+6}{6}$ coefficients. The limiting ratio becomes $9(2+\eta)^6/(2\prod_i w_i)$ with the same threshold at zero. One obtains a nonzero polynomial and vanishing ordinary derivatives of any fixed order at all sufficiently large integer visits in the narrower tube.

For the degree-92 assertion extend $J$ to a basis, take weights $(15/4,3,3,3,3)$ and $T=184$. The dimensions in the level argument are $183\,510\,607$ and $183\,441\,726$. Canceling terms through weight $2d$ leaves a strict saving of at least $1/4$ in the $H$ exponent. This count proves existence without constructing a matrix of that size.

## The product of ten readings

Here is how to select the basis for (3). In any unbounded sequence in (1), pass to a subsequence on which
$$
                  \frac{\log [R]}{\log H}\longrightarrow 1-\alpha_R
$$
for each reading. All $\alpha_R$ lie in $[0,1]$. The support $\{R:\alpha_R>0\}$ has row rank at most four. In fact a subsequential limit of the five errors in (2) lies on $q=\ell+3/8>0$, and the supported rows kill that nonzero limit.

For the first line of (1), one saving is at least $5/9+2\epsilon$. For the second, the three independent rows $A,B,J$ have total saving at least $5/9+2\epsilon$. Extend to a basis in either case and use
$$
        \prod_{i=1}^5(3+\alpha_i)
              \ge 3^5\big(1+\textstyle\sum_i\alpha_i/3\big)>288 .
$$

For the last line sort the positive values $z_R=\log(1+\alpha_R/3)$ decreasingly as $z_1,\ldots,z_s$, and set $z_{s+1}=0$. Write $r_j$ for the rank of the first $j$ rows. Greedy selection gives a basis of weight
$$
                       \sum_{j=1}^s r_j(z_j-z_{j+1}).
$$
The [rank check](check_small_minor_jets.py) shows that a subset of rank $r=1,2,3,4$ has size at most $2r-1$. Suppose the displayed weight were at most $C=\log(32/27)$. Then $(z_i)$ belongs to the convex hull of zero and the vectors having their first $j$ entries equal to $C/r_j$ and all others zero. Use coefficients $r_j(z_j-z_{j+1})/C$ and put the remaining mass on zero. Convexity gives
$$
 \sum_R\alpha_R=\sum_i3(\exp(z_i)-1)
 \le \max_{1\le r\le4}3(2r-1)((32/27)^{1/r}-1)=\rho.
$$
The last line of (1) gives at least $\rho+2\epsilon$, a contradiction. Thus the selected basis again passes (3).

For effectivity take the compact subsets of $[0,1]^{10}$ given by the respective weak lower bounds on the savings and the rank restriction on their support. The latter is a finite union of coordinate faces. Every vector in these sets admits a basis and rational lower savings in (3), with every positive chosen saving strictly below the corresponding coordinate. The resulting open sets relative to the cube have a finite subcover, found by enumeration and real elimination since $\rho$ is algebraic. For a zero chosen saving use the original uniform $O(H)$ bound. For a positive chosen saving $\beta$ the sector $[R]\le H^{1-\beta}$ contains the sequence eventually whenever its limiting saving exceeds $\beta$. Take the union of the resulting proper algebraic cuts. It remains proper by irreducibility. Outside the chosen size sectors the subsequence argument proves a bounded initial range on the real level. To compute its bound one may weaken the strict exponent margins in (1) by replacing $\epsilon$ by a smaller positive rational in the compact-set argument and replacing each irrational exponent in (1) by a slightly larger rational still within that margin. All size tests are then semialgebraic. This proves Theorem 1.

## Divisibility even when all ten readings are large

**Theorem 3.** Keep the hypotheses of Theorem 1. There is also a computable proper algebraic subset of $f=\ell$ containing all sufficiently large integer visits satisfying either
$$
 \gcd(2A,2B,2J)\ge H^{87/100}
 \qquad\text{or}\qquad
 \gcd(2A,2B,2J,2S)\ge H^{51/100}.                               \tag{5}
$$
Here the gcd is nonnegative, with the all-zero tuple already covered by (1). No restriction on its prime support is needed. These tests use the joint divisibility at the point. The argument does not require an individual reading to have a power saving.

For $q=3,4$ take $I$ generated by the first $q$ entries of $2A,2B,2J,2S$ in the rational level ring. We first check that the leading cubic $C$ of $f$ and the four leading quadratics form a regular sequence in six variables. Work in the normalized coordinates of (2) over the algebraic closure. The four equations from the quadratics are
$$
                xz=yv=t^2,\qquad xy=tw,\qquad w^2=zv.
$$
Where $t\ne0$ scale to $t=1$. Here $z=1/x$, $v=1/y$, $w=xy$ and $(xy)^3=1$. On this set
$$
 C=2+x^3+y^3+w^3+2z^3+2v^3-3(xz+zwv+yv)
   =3(x^3+x^{-3}-2),
$$
so the remaining projective set there is finite. At $t=0$ the first three quadratic equations give the union $x=y=0$, $x=v=0$, $y=z=0$. The fourth equation leaves respectively the irreducible cone $w^2=zv$ and two planes with $w=0$, each of affine dimension two. The cubic is nonzero on each as a polynomial, by taking just $z$, $y$, $x$ nonzero respectively. The common affine cone therefore has dimension one. Five homogeneous elements of codimension five in the polynomial ring are a regular sequence. This gives the assertion for both prefixes.

Write $N_d$ as in Lemma 2. For $p=ud/2$ integral, $0<u<1$ fixed rational, the space of classes of degree at most $d$ in $I^p$ has dimension at least
$$
 N_d\left(1-
    \frac{5!}{(q-1)!(5-q)!}\int_0^u y^{q-1}(1-y)^{5-q}\,dy-o(1)\right).
                                                                    \tag{6}
$$
Indeed the associated graded quotient by $I^p$ is a quotient of the homogeneous ring modulo $C$ and the $p$th power of the leading quadratic ideal $I_0$. In the latter calculation the $j$th layer $I_0^j/I_0^{j+1}$ is generated by $\binom{j+q-1}{q-1}$ products of degree $2j$ over the ring modulo $C,I_0$. Its cumulative Hilbert function through degree $d$ is therefore at most that binomial coefficient times the coefficient of $z^{d-2j}$ in
$$
                     \frac{(1-z^3)(1-z^2)^q}{(1-z)^7}.
$$
This last coefficient is $3\cdot 2^q(d-2j)^{5-q}/(5-q)!+O(d^{4-q})$ by cancellation of the factors $1-z$. Sum for $0\le j<p$ and substitute $y=2j/d$ to obtain (6). The finite coefficient bound itself suffices for an effective degree search.

Let $g$ denote the gcd in the chosen test and $\beta$ its exponent in (5). Use the ordinary weights $(2,3,3,3,3,3)$ of Lemma 2, with no small-minor assumption. On the space in (6) impose the level equations (4) with
$$
                    T=2d-\beta p+4k,
$$
for any fixed nonnegative integer $k$. The limiting ratio of their count to $N_d$ is $\frac{32}{27}(1-\beta u/4)^5$. In both cases this is strictly below the lower fraction in (6), by the following rational inequalities.
$$
\begin{array}{c|c|c|c}
q&u&\beta&\text{comparison}\\\hline
3&1/4&87/100&\frac{32}{27}(1-\beta u/4)^5<1-10u^3+15u^4-6u^5\\
4&3/8&51/100&\frac{32}{27}(1-\beta u/4)^5<1-5u^4+4u^5
\end{array}
$$
Consequently for sufficiently large $d$ in the stated progression the kernel contains a nonzero class $G$ in $I^p$. All operations are effective by rational linear algebra and ideal membership. For instance one can enumerate polynomial multiples of the generators of $I^p$ and of $f-\ell$ until the degree bound, the jet equations and nonvanishing modulo the level all hold.

The value of $G$ on the real level has size $o(H^{\beta p-4k})$ by the strict weight inequality. Every tangent derivative through order $k$ has size $o(H^{\beta p-k})$. Its class lies in $I^{p-k}$ by the product rule, taking $d$ large enough for $p>k$. Clear a fixed denominator from the polynomial representations in these ideals. At integer visits the resulting integers are divisible by $g^{p-k}\ge H^{\beta(p-k)}$. As $\beta<1$, they must all be zero beyond a computable initial interval. The earlier real elimination argument applies to the archimedean inequalities alone. This proves Theorem 3.

### Combining size and divisibility

One can use both savings at the same point. Let $0\le\beta<1$ and $0<u<1$ be rational. Use any basis of (2) and the size bounds $|R_i|\ll H^{1-\alpha_i}$ with rational $0\le\alpha_i\le1$. For $q=3$ or $4$ let $g$ be the corresponding gcd in (5). Integer visits with $g\ge H^\beta$ eventually lie on a computable proper algebraic subset whenever
$$
 \frac{9(2-\beta u/2)^5}{\prod_i(3+\alpha_i)}
   < 1-\frac{5!}{(q-1)!(5-q)!}\int_0^u y^{q-1}(1-y)^{5-q}\,dy .
$$
Indeed keep $T$ from Theorem 3 and use the weights of Lemma 2 in (4). Only the limiting ratio on the left changes. For example $q=4$, $\beta=u=1/4$ suffice when $|J|\le H^{3/5}$ by extending $J$ to a basis and giving it saving $2/5$. Neither of the two separate thresholds for $J$ and the four-way gcd is required here.

## What is left on the integer grid

The [mixed determinant theorem](fixed-mixed-levels.md#the-six-nonzero-cases) gives an effective last height on $J=0$. The new cuts allow many nonzero values at once. They do not force those values to vanish. Even if the resulting loci are settled, a visit with all ten readings comparable to $H$ and both gcds small gives no extra weight in (3) or sufficient divisibility in (5). The six-row rounding procedure still returns a candidate there. The remaining problem **for this method** is to decide that candidate on the integer grid at every sufficiently late scale. With OpenAI’s joint count and logarithmic Jacobian estimate the [full cutoff is already known](fixed-joint.md#1-a-bound-with-arbitrary-algebraic-shifts), even for arbitrary algebraic shifts.
