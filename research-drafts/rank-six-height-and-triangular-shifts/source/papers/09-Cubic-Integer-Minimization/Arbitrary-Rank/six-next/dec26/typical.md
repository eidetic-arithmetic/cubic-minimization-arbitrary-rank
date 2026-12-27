# A law at the typical height, including least denominators

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Ranks and the tail](last-visit.md#ranks-and-moments) · [Grid lattice and its dual](grid.md#2-why-just-one-projection-suffices)

## The translating lattice

At the scale of a typical last visit, several visits on the same denominator can occupy the same height range. Counting all the points can overcount the denominators. We give a leading term using the **actual** unimodular lattice of the ray at this scale. It allows correlations between all the visits and includes the effect of requiring the denominator to be in lowest terms. We need no equidistribution assumption on a diagonal orbit in the space of lattices.

Use [the independent algebraic ray, shift and window](last-visit.md#a-distribution-for-the-last-height), with $d=n-1$, $e=d\beta-1>0$, $U=MB$, $R=(M^n B^d)^{1/e}$ and $S$ the [maximum scale](grid.md#1-the-scale-in-every-dimension). Assume
$$
                             S/R\ge U^\sigma                         \tag{1}
$$
for some fixed $\sigma>0$. In particular this holds with $B=1$ on the shifted rank-six triangle. The shift must be retained in verifying (1). A rational point on the line would give $S=R$.

Put $H=MR$, $E=MBR^{-\beta}$. Write $p',a'$ for the last $d$ coordinates of the ray and shift. Use
$$
  L(h,y)=\big(h/H,\ (y-p'h)/E\big),\qquad
  \Gamma=L\mathbb Z^n,\qquad HE^d=1 .
$$
For a threshold $\tau>0$ define a region in $\mathbb R^n$ by
$$
            D_\tau=\{(t,z):t\ge\tau,\ t^\beta z\in A\}.
$$

Make the following random choices.

1. Take $s$ uniform on $[1,2]$ and $r$ independently uniform in a fundamental parallelepiped of $\Gamma$.
2. Keep the labels $k\in\mathbb Z^n$ for which $r+Lk\in sD_\tau$. If using all grid points, stop here.
3. For least denominators, at every prime $l$ independently take $(m_l,b_l)$ uniform in $\mathbb F_l\times\mathbb F_l^n$, independent also of $(s,r)$. When $m_l=0$ delete all labels $k\equiv-b_l\bmod l$.

Let $P_\tau$ be the probability that any label survives. Use $P_\tau^0$ for the probability before deletion. Translating $r$ by a lattice vector just shifts the uniform residues. The probabilities are thus independent of the chosen fundamental region. The initial number of labels has expectation
$$
       G_\tau=\frac{\operatorname{vol}(A)}{e}\tau^{-e}\int_1^2 s^n\,ds ,
$$
by translating the integral, so it is finite almost surely. Even if one takes just the first available label, its chance of survival conditional on the geometry is $1/\zeta(n+1)$. Hence
$$
                 P_\tau^0/\zeta(n+1)\le P_\tau\le P_\tau^0 .
$$

**Theorem.** Take the last height $H_m$ in the respective convention. For $\tau=U^{o(1)}$ in either direction, as $U\to\infty$ subject to (1),
$$
      \frac{\#\{M\le m\le2M:H_m\ge R\tau\}}{M+1}
                             =(1+o(1))P_\tau .                      \tag{2}
$$
The **absolute** error for $\tau\ge1$ is $O(U^{-c})$ on unrestricted grids and $O(\exp(-c\sqrt{\log U}))$ with least denominators, for some $c>0$. These absolute bounds hold uniformly also for thresholds bounded below by any fixed positive constant. The comparison of probabilities in (2) is relative even if $P_\tau$ tends to zero. We use the [effective product bound](../general/diagonal.md#1-a-uniform-statement-for-arbitrary-scales) derived from OpenAI's Theorem A. Classical Schmidt suffices for an ineffective version.

For [the actual rank-six sublevel](last-visit.md#the-actual-cubic-objective) take $R=M^4$ and $A=\{z:q(0,z)\le\ell+3/8\}$ for the fixed $\ell>-3/8$. Both assertions apply. In particular at $\ell=1/4$ the fraction of exact denominators reaching $M^4$ has the stated random-translate formula with absolute error $O(\exp(-c\sqrt{\log M}))$. The formula need not be evaluated by sampling. Cutting the region off at $t=N$ costs at most $G_N$, and omitting primes above $Z$ costs $O(G_\tau Z^{-n})$ by expectation. What is left uses finitely many ordinary volumes and residue classes.

## Two lattices at the same height

The lattice $\Gamma$ has a basis and inverse basis matrix of size $U^{o(1)}$. Indeed the argument for [a visit on every grid](last-visit.md#a-visit-on-every-grid) now has $HE^d=1$. The product bound with arbitrarily small loss gives shortest dual length at least $U^{-o(1)}$. Transference gives last minimum $U^{o(1)}$. One can take a lattice basis with the same bound in fixed dimension. For example take a shortest primitive vector, project along it and lift a basis inductively, reducing the components along the first vector. The projected last minimum is at most the original one. Use determinant one for the inverse bound. Take a half-open parallelepiped $\Pi$ in this basis.

The full lattice is
$$
  \mathcal L=\{(m/M,\ Lz-(0,ma'/E)):(m,z)\in\mathbb Z^{n+1}\}
$$
of covolume $1/M$. Its last minimum is $O(U^{-b})$ for some $b>0$, by [the dual estimate and transference](grid.md#2-why-just-one-projection-suffices) with height parameter $R$. Indeed $R$ is at least a fixed positive power of $U$, (1) puts it a power below $S$, and $M\ge U^{e\sigma}$ since $S\le RM^{1/e}$. Decrease $b$ so $M\ge U^b$.

For each $m$ choose the unique $z_m\in\mathbb Z^n$ for which
$$
                 r_m=Lz_m-(0,ma'/E)\in\Pi .
$$
At $s=m/M$, the point $x=(z_m+k)/m$ is a visit above the threshold if and only if $r_m+Lk\in sD_\tau$. Here $R\tau>2$ for large $U$. The primitive condition at $l$ is precisely the deletion rule with $(m_l,b_l)=(m,z_m)\bmod l$. All choices of $k$ on this grid use the **same** residues.

Initially cut $D_\tau$ at $t=U^\eta$ for small fixed $0<\eta<\sigma/3$. The probability of losing a visit this way is $O(U^{-c_1})$ in both experiments by [the tail count](last-visit.md#the-part-of-the-tail-with-no-collisions) and $G_{U^\eta}$. In the estimates below we may take $U^{-o(1)}\le\tau\le U^\eta$. Larger thresholds are covered by monotonicity for the absolute estimate.

## Testing all candidates with the same residues

Put $N=n+1$. The following elementary comparison will be used repeatedly. Let $F$ have absolute value at most one and depend only on the set of labels in the cut region and the residues $(m,z_m)\bmod q$. For $q\le U^\gamma$ with sufficiently small fixed $\gamma>0$,
$$
  \frac1M\sum_{M\le m\le2M}F =
       q^{-N}\sum_{a\bmod q}\int_{[1,2]\times\Pi}
                    F(s,r,a)\,ds\,dr + O(U^{-b/2}),                 \tag{3}
$$
where $a$ runs over the $N$-tuples. Replacing $1/M$ by $1/(M+1)$ changes the estimate by $O(1/M)$.

In each class tile by translates of a fundamental cell for $q\mathcal L$ with diameter $O(q U^{-b})$. Only the cells touching the boundary of $[1,2]\times\Pi$ or a change in membership of some $k$ contribute error. All relevant $Lk$ have size at most $U^{\eta+o(1)}$, hence there are at most $U^{n\eta+o(1)}$ choices by the inverse basis bound. For each the boundary lies on the translated surfaces
$$
      r=s(t,t^{-\beta}z)-Lk,\qquad
          \tau\le t\le U^\eta,\qquad z\in A,
$$
with $t$ an endpoint or $z\in\partial A$. With $s$ included these are finitely many Lipschitz images of bounded $n$-dimensional boxes with constants $U^{O(\eta)+o(1)}$. Use boundary charts for the fixed box or ellipsoid and rescale the $t$ interval. The $o(1)$ absorbs powers of $\tau^{-1}$ when $\tau<1$. The faces of the fundamental region have the same bound.

A mesh on the parameter boxes gives total volume $O(qU^{-b+O(\eta)+o(1)})$ for these boundary neighborhoods. After division by $M$ each residue class costs at most this volume times $q^{-N}$. Choose $\gamma<b/8$, then $\eta$ sufficiently small compared with $\gamma$ and the fixed data. Summing over the classes gives (3), even when the test varies arbitrarily from class to class. Taking $q=1$ proves the unrestricted absolute comparison.

## Large divisors on the original points

For $2\le Z=U^{o(1)}$ the error from dropping all deletion tests above $Z$ in the cut region is
$$
                   O(G_\tau Z^{-n}+U^{-c_2})                       \tag{4}
$$
in both experiments. The random bound follows from the expected count. For the actual points count every candidate $(m,z)$ with $l\mid m$ and $z\in l\mathbb Z^n$. This uses the region $1\le s\le2,\ w\in s D_\tau$ in $\mathcal L$, with the upper cut. For $Z<l\le U^\gamma$ the same tiling by $l\mathcal L$ as above gives at most
$$
                \frac{M}{l^N}(G_\tau+O(U^{-b/2})).
$$
Here one uses just one boundary and the lattice class zero.

For $l>U^\gamma$ take even all integer divisors this large. Write $\lambda_i$ for the successive minima of $\mathcal L$. The region fits in a ball of radius $C U^\eta$ and misses zero. The count for $l$ is at most
$$
            O\left(\prod_{i=1}^N(1+C U^\eta/(l\lambda_i))\right)
$$
and vanishes for $l>C U^\eta/\lambda_1$. The [successive minima tail calculation](grid.md#3-prescribing-the-patch-and-retaining-the-exact-denominator), with $\lambda_i\ll U^{-b}$ and $\prod\lambda_i^{-1}\asymp M$, bounds the sum by
$$
       O\left(M U^{N\eta-(N-1)\gamma}\log(2U)\right).
$$
Indeed the terms of degrees zero and one use the upper cutoff and the harmonic sum, while degree $j\ge2$ costs at most $O(M U^{j\eta-(j-1)\gamma-(N-j)b})$. This proves (4) after shrinking $\eta$.

## Apply residue deletions in bands

There are too many residues to apply (3) at the product of all primes through $Z$. A variant of the [prime bands used for three shifts](../../../../../research/incident-recovery/volume-ii/three-shifts/dec26/full-square.md#missing-marks-against-an-arbitrary-nonnegative-square) works even for the event that **some** label survives.

For given data let $R_l$ act on functions of a subset of the candidate labels by deleting the forbidden residue before evaluating the function. These commuting operators have supremum norm at most one, preserve vanishing on the empty set and are the identity unless $l\mid m$ (in the model, $m_l=0$). Take the function equal to one on nonempty sets and zero on the empty set. We want its value after all deletions.

In the band $Z^{2^{-j-1}}<l\le Z^{2^{-j}}$, $j\ge0$, expand the product in $R_l-I$, retaining all subsets of size at most $k_j=K+j$. Take only nonempty bands. The omitted operator has norm at most
$$
                 E_j=2^{k_j+1}\binom{N_j}{k_j+1},
$$
where $N_j$ counts the active primes of the band, those dividing $m$. Indeed expand successively up to the first $k_j+1$ differences on each branch and leave the remaining operators unexpanded, with norm at most one. The product of the truncated expansions differs from the true product on our function at the original candidate set by at most
$$
        \mathbf1_{\{\text{at least one initial label}\}}
                         \left(\prod_j(1+E_j)-1\right).               \tag{5}
$$
Expand each truncated operator as the exact one plus its error. This proves (5).

Choose $K=\lfloor\gamma\log U/(4\log Z)\rfloor$. Both the truncated comparison and the comparison for (5) only need squarefree moduli
$$
                 q\le Z^{\sum_{j\ge0}(K+j+1)2^{-j}}
                     =Z^{2K+4}\le U^\gamma
$$
for all large $U$. Each modulus occurs once in each expansion, with integrand bounded by $2^{\omega(q)}\le q$. Apply (3), at total cost $O(U^{-b/2+2\gamma})$. In the random model the residues for the primes of $q$ are exactly those of one uniform tuple modulo $q$, by the Chinese remainder theorem.

In this model the mean of (5) is at most
$$
    P_\tau^0\left(\prod_{j\ge0}
                  \left(1+\frac{(2C)^{K+j+1}}{(K+j+1)!}\right)-1\right)
                       \ll P_\tau^0 \exp(-K)
$$
for large $K$. Indeed a prime is active with probability $1/l$, independently of the initial geometry and the other primes. Each band's sum of these probabilities is bounded by a uniform $C$ by Mertens. This proves the same comparison up to the power error for the actual average of (5).

Combining the cutoff, (3), (4) and (5) gives absolute error
$$
          O\left(U^{-c_3}+G_\tau Z^{-n}+P_\tau^0\exp(-K)\right).       \tag{6}
$$
Taking $Z=\exp(\sqrt{\log U})$ proves the uniform absolute assertion. To see the relative assertion, first $P_\tau^0\ge U^{-o(1)}$ for $\tau=U^{o(1)}$. Indeed the portion $\tau\le t\le 2\tau$ has expected number $\asymp\tau^{-e}$ and maximum number $U^{o(1)}$ by the lattice basis bounds. In (6) take
$$
                   Z=\exp(\sqrt{\log U})\,(1+G_\tau/P_\tau^0).
$$
This is $U^{o(1)}$, so $K\to\infty$, and the error is $o(P_\tau^0)$. This finishes (2).

For the actual cubic, [the sublevel expansion](last-visit.md#the-actual-cubic-objective) traps all tests above $R\tau$ between those for two fixed-in-$t$ ellipsoids differing from $A$ by a layer of thickness $O((R\tau)^{-1/2})$. In the model the probability that any initial label lies in the difference is at most its expected count $O(\tau^{-e}(R\tau)^{-1/2})$. The same cut and boundary estimates hold uniformly for these ellipsoids, so both conclusions transfer.

## Reading the dependence on shape

At any fixed $\tau>0$, the proportion in (2) tends to zero along a sequence **if and only if** the shortest nonzero length of $\Gamma$ tends to zero. In one direction fix an upper cut in $t$ and take a shortest vector of length $\lambda$. The region $sD_\tau$ below the cut, projected modulo just the multiples of this vector, has volume $O(\lambda)$ by slicing parallel to the vector. Projection modulo the whole lattice cannot increase that volume. Send the cut to infinity using the initial expected count. In the other direction, if the shortest length stays bounded below on a subsequence, a packing bound gives a uniform maximum count in $\tau\le t\le2\tau$, whose mean is fixed and positive. Use the single-label survival bound.

Whenever the lattices converge to a unimodular lattice, the model converges to the same recipe on that lattice. Take converging bases, truncate the region and the prime tests, then use bounded convergence outside the measure-zero window boundaries. Both truncation errors are uniform. Thus even the question of a **positive lower limit** at typical height can be posed entirely in terms of the homogeneous approximation of $p$. The translation affects the separation in (1), and then disappears from the leading probability.

[Finite checks](check_typical.py) test the lattice determinants, the common residue rule, and the error estimate for the truncated deletion operators.
