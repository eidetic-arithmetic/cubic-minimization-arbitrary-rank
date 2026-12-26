# Tail rates on a dependent orbit closure

[Joint law and notation](README.md#joint-logarithmic-law) · [Full-torus asymptotic](README.md#tail-on-the-full-torus)

The dependencies of the phases determine a family of coordinate sets that are independent on the tangent space to their orbit closure. This family determines the leading exponential rate of the tail and the relative sizes of the comparator multiplicities during a large visit. A lattice sum of sections of boxes gives the tail up to exponentially smaller error.

## The rate and the typical large visit

Use $G,\mu,U,a,\alpha,A,P,k_*,K_i$ from the [joint law](README.md#joint-logarithmic-law), with $m=\sum_i\ell_i$ and $A_0=A(0)$. Let $W\subset\mathbb R^k$ be the tangent space to the identity component $G^\circ$, and write $d=\dim W$. Let $\mathcal B$ be the sets of $d$ coordinate maps that form a basis of $W^*$. These are the bases of the linear matroid of the coordinate maps. None of the coordinate maps is zero, since each coordinate projection of $G$ is onto a circle. Define
$$
 \rho(w)=\max_{B\in\mathcal B}\sum_{i\in B}w_i,\qquad
 L=\min_{\substack{w_i>0\\ \prod_i w_i^{\ell_i}\ge1}}\rho(w).
$$
Then the tail satisfies
$$
\lim_{x\to\infty}\frac{-\log\Pr(P>x)}{x^{1/m}}=aL. \tag{1}
$$
The minimizing $w=w^*$ is unique. It can be read from the unique maximum $p^*$ of $\sum_i\ell_i\log p_i$ on the convex hull of the basis indicators $\{\mathbf 1_B:B\in\mathcal B\}$. All $p_i^*>0$, and
$$
 L=m\prod_i(p_i^*/\ell_i)^{\ell_i/m},
 \qquad w_i^*=\frac{L\,\ell_i}{m\,p_i^*}. \tag{2}
$$
Under the conditional law given $P>x$, the vector $(K_i(u_i)/x^{1/m})_i$ converges in probability to $w^*$, and the elapsed time $t$ converges in probability to zero.

For independent coordinates $\mathcal B=\{\{1,\ldots,k\}\}$, giving $p_i^*=1$, $w_i^*=\ell_i/\prod_j\ell_j^{\ell_j/m}$, and the exponential rate in (8) of the [full-torus formula](README.md#tail-on-the-full-torus). If $d=1$ all singletons are bases and $p_i^*=\ell_i/m$, so $w_i^*=1$ and $L=1$. In particular the rate $a$ holds for all such rank-one dependences, regardless of the nonzero slopes of their coordinate maps.

### Coordinate boxes

Uniformly for integer $j_i\ge0$, the superlevel boxes satisfy
$$
 \mu\{u:K_i(u_i)\ge j_i\ \text{for all }i\}
             \asymp \exp(-a\,\rho(\mathbf j)). \tag{3}
$$
For $j_i\ge1$ the coordinates allowed by $K_i\ge j_i$ include an interval about zero of length $\gg e^{-aj_i}$, with at most zero itself removed, and are contained in an interval of length $\ll e^{-aj_i}$. For $j_i=0$ the whole circle is allowed. For the upper bound in (3), choose a maximizing basis $B$ in $\rho(\mathbf j)$. Projection onto those coordinates sends Haar measure on $G$ to Haar on $\mathbb T^d$, since the map on $W$ is invertible and the map of tori is onto. This proves the upper bound.

For the lower bound use the same basis to parametrize $W$ near zero. If the $i$-th coordinate is a nonzero linear combination of basis coordinates indexed by $J_i\subset B$, then $j_b\ge j_i$ for each $b\in J_i$. Otherwise the replacement of $b$ by $i$ would give a basis of strictly larger total weight. A small fixed multiple of the box $\prod_{b\in B}[-e^{-aj_b},e^{-aj_b}]$ in these coordinates therefore lies in every relevant superlevel interval, aside from null coordinate-zero slices. Haar measure in a sufficiently small neighborhood of zero is a positive constant times Euclidean volume on $W$, yielding the lower bound. The bases form a finite set, so the constants in (3) are uniform.

### Computing the minimum

A convex combination of all bases has strictly positive coordinates, and the logarithmic objective tends to minus infinity on approaching any zero coordinate. Its strict concavity gives the unique interior-coordinate maximum $p^*$. Put $T=\prod_i(p_i^*/\ell_i)^{\ell_i/m}$. The weighted arithmetic–geometric mean gives
$$
 \rho(w)\ge p^*\cdot w
 \ge mT\left(\prod_i w_i^{\ell_i}\right)^{1/m}
$$
with equality in the second inequality precisely when all $w_i p_i^*/\ell_i$ are equal. The directional derivative condition on $p^*$ gives $\sum_i(\ell_i/p_i^*)(p_i-p_i^*)\le0$ for all $p$ in the basis hull. Thus $p^*$ attains $\rho(w^*)$ for $w_i^*=T\ell_i/p_i^*$. This yields equality, proves (2), and shows that every minimizing $w$ equals $w^*$.

## The tail as a lattice sum of box sections

Write $s=x^{1/m}$, and let
$$
 \kappa_G=\big([G:G^\circ]\operatorname{covol}_W(W\cap\mathbb Z^k)\big)^{-1}.
$$
For $j\ge2$, set $d_j=U^{1-j}$ and define
$$
 I_{i,j}^{\ge}=
   \left[-\frac{\log(1+d_j)}{b_i},-\frac{\log(1-d_j)}{b_i}\right],
 \qquad I_{i,j}=I_{i,j}^{\ge}\setminus I_{i,j+1}^{\ge}.
$$
There exist $\eta,\epsilon>0$, fixed by the family, such that
$$
 \Pr(P>x)=
 \frac{\kappa_G}{a}\!
 \sum_{\substack{\mathbf j\in\mathbb Z^k\\ j_i\ge\eta s\ \forall i}}
       \operatorname{vol}_W\left(W\cap\prod_i I_{i,j_i}\right)
       \log^+\frac{\prod_i j_i^{\ell_i}+A_0}{x}
   +O\bigl(e^{-(aL+\epsilon)s}\bigr). \tag{4}
$$
Interval endpoints have zero Haar measure and can be assigned either way. For the finite accuracy in (4), the sum can also be restricted to $\max_i j_i\le M s$ for sufficiently large fixed $M$. Each section volume is the volume of a finite union of sections by rectangular boxes. On the full torus the volumes in (4) become the products of the one-coordinate masses used in the [full-torus calculation](README.md#reduction-to-an-integer-sum).

### Tail reduction on $G$

Every coordinate is contained in some basis, so $\max_i j_i\le\rho(\mathbf j)$. Integer profiles with $h\le\rho(\mathbf j)<h+1$ number at most $O((1+h)^k)$. By (3) and the homogeneous minimization defining $L$, for $z\ge1$,
$$
 \Pr(k_*>z)\ll (1+z^{k/m})e^{-aL z^{1/m}}. \tag{5}
$$
For a lower bound take $j_i=\lceil w_i^* z^{1/m}\rceil+1$, ensuring strict inequality and $\rho(\mathbf j)\le L z^{1/m}+2d$ in (3).

Take $\theta>0,\sigma>1$ so that $\lambda=\sigma^m/(U^{1-\theta}-1)<1$. As in the [full-torus reduction](README.md#reduction-to-an-integer-sum), if all $k_*(u-j\alpha)\le \sigma^m x U^{\theta j}$ for $j\ge1$, their weighted past is at most $\lambda x$. Equation (5) and Haar invariance give $\Pr(A>\lambda x)\ll e^{-(aL+\epsilon_1)s}$. Fix $M>L$ and choose $c>0$ small. Outside the neighborhood
$$
 I=\{u:\max_i\|u_i\|<e^{-cs}\},
$$
one $K_i\le (c/a)s+O(1)$. If also $\rho((K_i)_i)\le M s$, every other $K_i\le M s$, and the product is less than $(1-\lambda)x$ for small $c$. Equation (3) bounds $\Pr(\rho((K_i)_i)>M s)$ by a polynomial times $e^{-a M s}$. This makes the contribution to the tail integral outside $I$ exponentially smaller than $e^{-aL s}$, after applying Hölder with a sufficiently large fixed moment. The second logarithm in (6) of the joint law is negligible by the same bound on $A$.

On $I$, the first $\lfloor s^2\rfloor$ past terms equal their terms at zero, by the individual threshold gaps. The integrated difference of the remaining past terms is $O(e^{-a s^2/2})$. This is the same one-coordinate endpoint estimate used in the [full-torus reduction](README.md#reduction-to-an-integer-sum), and it works for Haar measure on $G$ since $A\in L^1(\mu)$. Replace $A$ by $A_0$ using the Lipschitz logarithm. Removing $e^{-\tau}$ costs $O(e^{-cs})\Pr(k_*+A_0>x)$, exponentially smaller by (5). The simplified integral can be extended from $I$ to $G$ by the same small-coordinate estimate.

To discard profiles with some $j_i<\eta s$, again use the small-coordinate estimate for $\rho(\mathbf j)\le M s$ with $\eta$ small, now with the threshold $x-A_0$. The remaining profiles already have exponentially small error by (3). For $j_i\ge\eta s$ the relevant coordinate boxes lie in an arbitrarily small neighborhood of zero, where the group lifts to $W$ and Haar measure has density $\kappa_G$. The condition $K_i=j_i$ is exactly the section of $\prod_i I_{i,j_i}$, modulo null slices. This proves (4).

### Rate and conditional concentration

The preceding reduction and (5) give an upper bound for $\Pr(P>x)$ that is a polynomial in $s$ times $e^{-aLs}$. For the lower bound choose $K_i\ge\lceil w_i^*s\rceil+1$ for every $i$. Equation (3) gives this event measure $\gg e^{-aLs}$. There $k_*\ge x(1+c_1/s)$ for some $c_1>0$ and $\tau=O(e^{-c_2s})$; an interval of times of length $\gg 1/s$ now gives $P>x$ by (5) of the joint law. This proves (1).

To control the phase profile of a large visit, the positive-time law $P=e^{-t}(A+\mathbf 1_{\{t\ge\tau\}} k_*)$ and the bounds above make $\Pr(P>x,\ u\notin I)$ exponentially smaller. On $I$ the integrated error for $A-A_0$ shows that the event $|A-A_0|>1$ there is superexponentially small as a function of $s$. For the remaining upper-tail mass, the profile $w_i=K_i/s$ obeys $\prod_i w_i^{\ell_i}>1-O(s^{-m})$. In any bounded set of such profiles separated a fixed positive distance from $w^*$, the minimum of $\rho$ is at least $L+\epsilon_2$ for all large $s$, by compactness and uniqueness. Profiles outside a sufficiently large bounded set already have a higher cost. Equation (3) gives exponential savings for both events compared to the lower bound. Finally any $t>\epsilon_3>0$ forces $k_*>e^{\epsilon_3}x-A_0-1$ on the remaining mass, with exponential saving by (5). These bounds prove the two conditional convergence claims.
