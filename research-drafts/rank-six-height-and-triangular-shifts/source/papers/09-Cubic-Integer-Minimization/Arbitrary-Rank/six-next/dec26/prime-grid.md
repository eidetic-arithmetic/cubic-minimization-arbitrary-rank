# Last visits when the denominator is prime

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Typical heights](typical.md#the-translating-lattice) · [The earlier tail for all denominators](last-visit.md#the-part-of-the-tail-with-no-collisions) · [Oscillating cubic examples](oscillation.md#a-fixed-cubic-can-oscillate)

For the fixed shifted triangle, denominators which are **prime** in $[M,2M]$ reach height at least
$$
                         M^{4+2/45-o(1)}
$$
on the orthant sublevel $f\le1/4$. Above the typical height $M^4$ we obtain a leading term for the tail through this range. At typical height the random translate of the homogeneous lattice still gives the law. There is no residue deletion. In every odd rank at least five the [same cubic examples](oscillation.md#building-the-rational-cubic) have oscillating typical heights on the primes.

The main additional step is to exclude rational resonances of the Fourier modes of a torus that changes with the denominator scale. A bound on the distance of a single mode from the integers would not suffice. We use the [effective product inequality](../general/diagonal.md#1-a-uniform-statement-for-arbitrary-scales) from OpenAI's Theorem A. Classical Schmidt gives the conclusions without effective thresholds.

## 1. The two ranges

Use the [last-height setting](last-visit.md#a-distribution-for-the-last-height) with $B=1$. Thus $p=(1,p')$ is a vector of $n\ge2$ real algebraic numbers independent over $\mathbb Q$, $a=(0,a')$ is algebraic, $d=n-1$, $\beta$ is rational, $e=d\beta-1>0$ and
$$
                R=M^{n/e}.
$$
Suppose the line $a+\mathbb R p$ contains no rational point. Use a box or solid ellipsoid $A\subset\mathbb R^d$ with nonempty interior, and write $H_m$ for the last $T=x_0\ge2$ with
$$
         x\in m^{-1}\mathbb Z^n,\qquad T^\beta(x'-Tp'-a')\in A .
$$
One may require least denominator $m$. The [lower bound on every grid](last-visit.md#a-visit-on-every-grid) guarantees visits for large $m$. In the ranges below, a prime $m$ automatically gives least denominator $m$, since otherwise $x$ is integral and all such heights are bounded independently of $M$ by [the fixed-grid bound](grid.md#1-the-scale-in-every-dimension).

Let $\mathcal P_M$ denote the primes in $[M,2M]$, and let $\mathbb E_p,\Pr_p$ denote their uniform average and probability. At the typical height use
$$
    \Gamma=\{(h/(MR),(y-p'h)/(MR^{-\beta})):(h,y)\in\mathbb Z^n\},
        \qquad D_\tau=\{(t,z):t\ge\tau,\ t^\beta z\in A\}.
$$
Let $F_\tau(s)$ be the probability that a Haar translate of $\Gamma$ hits $sD_\tau$. This is the normalized volume of the image of $sD_\tau$ in $\mathbb R^n/\Gamma$.

**Theorem 1.** There is $c>0$ such that, uniformly for $\tau$ bounded below by any fixed positive constant,
$$
           \Pr_p(H_m\ge R\tau)=\mathbb E_p F_\tau(m/M)+O(M^{-c}).     \tag{1}
$$
The formula holds also for $\tau=M^{o(1)}$ in either direction, and in this range the error is relative $o(1)$. For $0\in A$ we then have
$$
     \Pr_p(H_m\ge R\tau)=(1+o(1))\int_1^2 F_\tau(s)\,ds.
$$
For fixed $0<q<e$, the prime average of $(H_m/R)^q$ differs by $o(1)$ from the $q$th moment in the [unrestricted random-translate model](typical.md#the-translating-lattice), with $s$ uniform on $[1,2]$.

**Theorem 2.** Fix rational $0<\delta<\kappa$ satisfying
$$
    (2n+3)e\kappa<1,\qquad (2n-1)e\kappa<(1+\beta)/e .                \tag{2}
$$
For $M^\delta\le\tau\le M^\kappa$, some $c>0$ gives
$$
   \Pr_p(H_m\ge R\tau)=
       \frac{\operatorname{vol}(A)}{e}\,\tau^{-e}
             \mathbb E_p (m/M)^n\, (1+O(M^{-c})).                   \tag{3}
$$
The mean in (3) is $(2^{n+1}-1)/(n+1)+o(1)$. Retaining the prime mean avoids an error from replacing prime density by constant density.

For the [actual rank-six cubic](last-visit.md#the-actual-cubic-objective) both theorems apply to each fixed rational orthant sublevel $f\le\ell$, $\ell>-3/8$, with
$$
     n=6,\quad e=3/2,\quad R=M^4,\qquad
     \operatorname{vol}(A)=\frac{64\pi^2 ab}{405}(\ell+3/8)^{5/2},
$$
where here $a,b$ in the volume are the positive cube roots of two and three. The two bounds in (2) allow every $\kappa<2/45$, proving the asserted lower bound on the maximum. The upper bound $M^{14/3+o(1)}$ from all grids still leaves a gap for primes.

## 2. Avoiding rationals as well as integers

Choose $\kappa_1>\kappa$ satisfying (2) strictly, and choose
$$
     2 e\kappa_1 < b <
       \min\left\{\frac{1-e\kappa_1}{n+1},
                     \frac{(1+\beta)/e-e\kappa_1}{n-1}\right\}.      \tag{4}
$$
In Theorem 1 take any small admissible $\kappa,\kappa_1$. For $1\le\rho\le M^{\kappa_1}$ put
$$
 L=R\rho,\quad H=ML,\quad E=ML^{-\beta},\quad D=\rho^e,
 \qquad \Gamma_\rho=\{(h/H,(y-p'h)/E):(h,y)\in\mathbb Z^n\}.
$$
Its covolume is $D$, and $H E^d=D^{-1}$. Write $v=(0,-a'/E)$. At $s=m/M$ membership of a grid point with $T/L=t$ in the prescribed window is precisely
$$
                      (t,z)\in D_0^*,\qquad s(t,z)\in mv+\Gamma_\rho,
 \quad D_0^*=\{(t,z):t>0,\ t^\beta z\in A\}.
$$

The full lattice $\{(m/M,mv+\lambda):m\in\mathbb Z,\lambda\in\Gamma_\rho\}$ has dual vectors
$$
         (M(k-\xi\cdot v),\xi),\qquad
         \xi=(H r\cdot p,E r'),\quad (k,r)\in\mathbb Z\times\mathbb Z^n.
$$
Every nonzero vector here has length $\gg M^{b}$, uniformly in $\rho$. To see this use [the dual product argument](grid.md#2-why-just-one-projection-suffices) with the following explicit costs. In each rational subspace of dimension $j$ with some $r\ne0$, keep $r\cdot p$ and, if independent, $k+r\cdot a$ and complete from $r'$. With both retained the scale product is
$$
       HM E^{j-2}\ge M/D\ge M^{1-e\kappa_1}.
$$
With only the first the subspace lies on a graph $k+r\cdot a=\lambda(r\cdot p)$, so $j\le n-1$ by the irrational-line assumption. Now
$$
       H E^{j-1}=M^{(n-j)(1+\beta)/e}\rho^{1-(j-1)\beta}
             \ge M^{(1+\beta)/e-e\kappa_1}.
$$
In both cases the product exceeds $M^{bj}$ by a fixed power. A vector of scaled length $\le M^b$ has polynomially bounded coefficients by inversion. Apply the product inequality with sufficiently small loss and descend through the finitely many proper rational exceptions, as in the cited argument. For $r=0$ the conclusion is immediate. The same proof for $\Gamma_\rho^*$ alone gives
$$
           \lambda_1(\Gamma_\rho^*)\ge D^{-1/n} M^{-o(1)}.            \tag{5}
$$
Indeed the scale product in dimension $n$ is $D^{-1}$ and in every smaller dimension it is bounded below by the second display. All uses of $M^{o(1)}$ here allow any specified fixed power loss.

Fix $a_0$ with $2e\kappa_1<a_0<b$. For $0\ne\xi\in\Gamma_\rho^*$ with $|\xi|\le M^\eta$ and $\eta>0$ sufficiently small, put $\theta=\xi\cdot v$. For **every** $1\le q\le M^{a_0}$,
$$
                         \|q\theta\|_{\mathbb R/\mathbb Z}
                                    \gg M^{b-1}.                   \tag{6}
$$
Indeed $q|\xi|=o(M^b)$ and we use the full dual with $q\xi$ in place of $\xi$. Dirichlet approximation up to $\lfloor M^{1-a_0}\rfloor$ now gives a reduced fraction $c/q$ with
$$
           M^{a_0}<q\le M^{1-a_0},\qquad |\theta-c/q|\le q^{-2}.
$$
Reduction of the fraction only improves the bound on $\|q\theta\|$ that excludes smaller denominators.

Use Vaughan's exponential-sum inequality for the von Mangoldt function [R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Chapter 3], in the form
$$
   \sum_{m\le X}\Lambda(m)e^{2\pi i m\theta}
        \ll (X q^{-1/2}+X^{4/5}+X^{1/2}q^{1/2})\log^4(2X).
$$
Subtract endpoints, remove prime powers and use partial summation. Since $a_0<1/(n+1)$, for every interval $I\subseteq [M,2M]$,
$$
    \left|\mathbb E_p \mathbf1_I(m)e^{2\pi i m\theta}\right|
                           \ll M^{-a_0/2+o(1)}.                    \tag{7}
$$
This is an absolute discrepancy estimate with the full prime count in its denominator.

## 3. Smooth the projected set

Let $\pi_\rho$ be projection modulo $\Gamma_\rho$. First take
$$
                 W=\{(t,z):1\le t<2,\ t^\beta z\in A\}.
$$
Uniformly for the above $\rho$, we claim
$$
      \Pr_p\big(\pi_\rho(mv)\in\pi_\rho((m/M)W)\big)
        =\mathbb E_p\,\mu_\rho\big(\pi_\rho((m/M)W)\big)
                              +O(M^{-c}/D),                        \tag{8}
$$
where $\mu_\rho$ is normalized Haar measure. Open and closed boundary conventions are both allowed. We will also use this for $\rho=1$ and $W$ cut instead by $\tau\le t\le M^\lambda$, with $\lambda>0$ small enough and $\tau$ bounded below or $M^{o(1)}$. If $\tau>M^\lambda$ this cut is empty.

Here are details of uniformity. Split $s=m/M$ into intervals of length at most $M^{-\eta/3}$, with $O(M^{\eta/3})$ intervals, and freeze it at $s_0$ in each. In ambient space enlarge and erode $s_0W$ by radius $w=M^{-\eta/4}$. Project the two resulting sets to the torus, then smooth their indicators. Use a fixed nonnegative smooth kernel of mass one rescaled to radius $w/4$ and periodized, with convolution relative to Lebesgue volume. The resulting functions bound the indicators throughout each interval. Indeed in ambient space the change of scale and its inverse displace points near the bounded region by $O(M^{-\eta/3+O(\lambda)+o(1)})=o(w)$, taking $\lambda$ sufficiently small. Enlarging and eroding before projection allows points with several preimages. For the lower bound, if the point is counted after a translation by at most $w/4$ in the eroded set, a lift within $w/4$ belongs to the actual set. The upper bound uses the corresponding lift of a point in the actual set.

The integral difference is $O(M^{-\eta/4+O(\lambda)+o(1)}/D)$. Indeed the difference before smoothing is contained in the projection of the ambient boundary layer, whose measure drops by at least the normalization factor $1/D$ on projection. The ambient volume estimate follows by covering the finitely many boundary charts. Use endpoints in $t$ and the maps $(t,z)\mapsto(t,t^{-\beta}z)$ on boundary charts of $A$. After rescaling parameter boxes they have Lipschitz bounds $M^{O(\lambda)+o(1)}$. A mesh of side $w$ divided by the Lipschitz bound gives the claimed volume. For the single dyad use $\lambda=0$ in these estimates.

The smoothed Fourier coefficients at $\xi\in\Gamma_\rho^*$ have absolute value at most $C_J(1+w|\xi|)^{-J}$ for each fixed $J$, by integration by parts on the kernel. By (5) there are at most $O(D X^n M^{o(1)})$ frequencies of length at most $X\ge1$, by packing. Summing dyadically for $|\xi|>M^\eta$ gives an arbitrarily small power error by increasing $J$. For the remaining nonzero frequencies (7) bounds the total error, over all intervals, by
$$
                   M^{\eta/3+n\eta-a_0/2+o(1)}D .
$$
To obtain $o(1/D)$ by this bound alone would cost $D^2$. Use also the integral bound on each coefficient from its unsmoothed indicator, $O(1/D)$ on a dyad, since the ambient volumes are bounded. For the long cut $D=1$ the bound one suffices. The resulting error is
$$
                  O(M^{(n+1)\eta-a_0/2+o(1)})=O(M^{-c}/D),
$$
by $a_0/2>e\kappa_1$, reducing $\eta$ first and then $\lambda$. The zero frequency lies within the integral difference already estimated. This proves (8).

## 4. The prime tail

For $M^\delta\le\tau\le M^\kappa$, choose $0<\lambda<\min(\kappa_1-\kappa, e\delta/2)$. Up to $T=R\tau M^\lambda$, there cannot be two visits above $R\tau$ in the same translate, even a random one in (8). In the coordinates of $\Gamma_\tau$, the difference would give a nonzero integer vector $(h,y)$ with
$$
    |h|\ll M R\tau M^\lambda,\qquad
    |y-p'h|\ll M(R\tau)^{-\beta}.
$$
The product of the bounds is $O(\tau^{-e}M^\lambda)$. Apply the [no-collision proof](last-visit.md#the-part-of-the-tail-with-no-collisions), using that the errors tend to zero and the coordinates of $p$ are independent. In particular on each full dyad here the projected volume in (8) is the ambient volume divided by $D$.

Sum (8) over full dyads from $R\tau$ up to the largest dyadic endpoint at most $R\tau M^\lambda$. The left sides count disjoint denominators. A dyad starting at $R\rho$ contributes
$$
      \mathbb E_p (m/M)^n\,\operatorname{vol}(A)\,
                    \rho^{-e}\int_1^2 t^{-1-e}\,dt
       +O(\rho^{-e}M^{-c}).
$$
The omitted real integral costs $O(\tau^{-e} M^{-\lambda e})$. The omitted actual visits, even on **all** grids, number $O(M\tau^{-e}M^{-\lambda e})$ by the [all-denominator tail](last-visit.md#a-distribution-for-the-last-height). Indeed $R M^{\kappa_1}$ is a fixed power below $S$ there. The full scale ratio is $M^{1/e}$, and a projection of dimension $j<n$ with $e_j>0$ has ratio $M^{(n-j)(1+\beta)/(e e_j)}$, as follows by dividing the [two scales](grid.md#1-the-scale-in-every-dimension) by $R$. Both exceed $M^{\kappa_1}$ by (2). Dividing the omitted count by the number of primes costs just one extra logarithm. This proves (3).

## 5. Typical heights and moments

Use (8) with $\rho=1$ and the long cut. Dropping the upper cutoff costs $O(M^{-\lambda e}\log M)$ by the same all-grid bound and by the expected number of hits in the omitted region. This proves (1). For $\tau=M^{o(1)}$ the model probability at every $s\in[1,2]$ is $\ge M^{-o(1)}$ by [the basis estimate](typical.md#two-lattices-at-the-same-height). Indeed the expected count in $[\tau,2\tau]$ is $\asymp\tau^{-e}$ and the maximum count there is $M^{o(1)}$ in a basis with matrix and inverse of subpower size.

For $0\in A$, the function $F_\tau(s)$ is nondecreasing. Translate the beginning of $sD_\tau$ to first coordinate zero. At first coordinate $t\ge0$ the transverse region is
$$
                          \frac{s^{1+\beta}}{(t+s\tau)^\beta} A,
$$
increasing by convexity. For $\tau=M^{o(1)}$ one has $F_\tau(2)\ll (\log M)F_\tau(1)$. Indeed truncate at $M^\lambda$ at cost $O(M^{-\lambda e})$ and split into $O(\log M)$ dyads, completing the last one. On each dyad a bounded number of translates of the region at $s=1$ cover its dilation by two. This follows by scaling the dyad to a fixed bounded body with interior. Project the translates modulo the lattice and add their measures. The classical prime number theorem with its zero-free-region error, applied by partial summation to this monotone function, now replaces the prime mean by the mean with density proportional to $1/\log(Ms)$ with error $O(F_\tau(2)\exp(-c\sqrt{\log M}))$. The density itself differs from one by $O(1/\log M)$ relatively. This proves the relative comparison with the continuous model.

For any of the stated boxes and ellipsoids the same comparison holds with absolute error $o(1)$ at fixed $\tau$. Indeed changing $s$ by $\Delta s$ changes the projected probability by at most the volume of the ambient symmetric difference, $O_\tau(|\Delta s|)$ by the cross sections and $e>0$. The constants are uniform on compact positive intervals of $\tau$. To pass to the $q$th moment, use (1) and $F_\tau(s)\ll\tau^{-e}$ up to $\tau=M^\mu$ for small fixed $\mu>0$ with $\mu e<c$. Beyond this, the [all-grid rank bound](last-visit.md#ranks-and-moments) gives a probability $\ll_\epsilon M^\epsilon(\log M)\tau^{-e}$ for every $\epsilon>0$. Take $\epsilon<\mu(e-q)$. These bounds give uniform integrability, proving the moment assertion.

Finally, the [actual cubic comparison](last-visit.md#the-actual-cubic-objective) encloses each test above $R\tau$ between tests for two ellipsoids with boundary levels differing by $O((R\tau)^{-1/2})$. Their expected count difference is $O(\tau^{-e}(R\tau)^{-1/2})$ and the boundary estimates above are uniform for them. This gives the same formulas and moment comparison. It also applies to the [oscillating examples](oscillation.md#building-the-rational-cubic), with the unrestricted model. Hence the prime-denominator fractions and subcritical moments for those cubics have the same limit intervals and logarithmic averages as the unrestricted all-grid statistics. In particular the mean can oscillate for primes in every odd rank at least seven.

The [finite checks](check_prime_grid.py) cover the scaling identities, the dual pairing and the two numerical thresholds in the triangle. The location of the largest visit on prime grids to within subpowers, and the shape of the typical six-dimensional lattice, remain open.
