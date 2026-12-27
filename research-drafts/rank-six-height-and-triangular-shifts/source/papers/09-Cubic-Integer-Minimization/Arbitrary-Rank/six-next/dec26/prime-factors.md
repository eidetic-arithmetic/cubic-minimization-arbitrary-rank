# The prime factors of an actual last visit

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The last height on each denominator](last-visit.md#a-distribution-for-the-last-height) · [When the denominator is prime](prime-grid.md#1-the-two-ranges)

On the fixed $2,3$ triangle at sublevel $1/4$, take any fixed $0<\delta<1/3$ and $M$ large. There are last visits above $M^{14/3-\delta}$ with the following arithmetic at once.

* The denominator $m\in[M,2M]$ and all six numerators are **pairwise coprime**.
* Every prime dividing any of these seven integers exceeds $M^\eta$ for some fixed $\eta>0$ depending on $\delta$. Thus each has a bounded number of prime factors, with multiplicity.

This reaches the maximum exponent with arbitrary fixed power loss. Primality of the denominator itself is a stronger restriction in one coordinate. The [prime tail](prime-grid.md#1-the-two-ranges) reaches $M^{4+2/45-o(1)}$. Here the number of permitted prime factors can depend on the power loss. We also compute the density of pairwise coprimality alone and give a joint normal law.

## 1. Statements

Take the [independent real algebraic ray, algebraic shift and fixed window](last-visit.md#a-distribution-for-the-last-height) with $B=1$, $d=n-1$, $e=d\beta-1>0$ and $R=M^{n/e}$. Put $N=n+1$. Use the [maximum scale $S$](grid.md#1-the-scale-in-every-dimension). For $M\le m\le2M$ let $H_m$ be the largest visit, either on the unrestricted grid or with denominator exactly $m$. For a fixed sufficiently small rational $\delta>0$, take
$$
          R M^\delta\le L\le S M^{-\delta},\qquad
          V=M(R/L)^e,\qquad
          C_A=\frac{\operatorname{vol}(A)}{e}\frac{2^N-1}{N}.
$$
For each $m$ with $H_m\ge L$ write $x_m$ for the actual last point and
$$
                     z_m=(m,m x_m)\in\mathbb Z^N.
$$
The point at its height is unique since $mL^{-\beta}=o(1)$. All coordinates are eventually nonzero by independence. The conclusions also apply to the [actual orthant sublevel](last-visit.md#the-actual-cubic-objective) with its indicated ellipsoid, in particular $f\le1/4$.

**Theorem 1.** In either convention the count with all coordinates of $z_m$ pairwise coprime is
$$
       C_A V\prod_p\left((1-1/p)^N+\frac Np(1-1/p)^{N-1}\right)
                     +O(V M^{-c})                                      \tag{1}
$$
for some $c>0$. With pairwise coprimality and with every prime factor of every coordinate greater than $M^\eta$, the count is
$$
                         \asymp V/(\log M)^N                            \tag{2}
$$
for a sufficiently small fixed $\eta>0$.

For the uniform distribution over all $m$ reaching $L$, write $\omega(b)$ for the number of distinct prime factors of $|b|$. Then the vector
$$
      \left(\frac{\omega(z_{m,i})-\log\log M}{\sqrt{\log\log M}}\right)_{i=1}^N
                                                                      \tag{3}
$$
converges jointly in moments and distribution to independent standard normal variables. This remains true on conditioning on pairwise coprimality. All conclusions are uniform in the indicated range of $L$. The power estimates use the effective linear exceptions of [the grid theorem](grid.md#1-the-scale-in-every-dimension) from OpenAI's Theorem A. Classical Schmidt suffices for the same estimates with ineffective constants.

## 2. Congruences at the maximum

Work first with unrestricted grids. For some $b,c_0>0$, uniformly in $q\le M^b$ and **any subset** $E\subseteq(\mathbb Z/q)^N$, one has
$$
   \#\{m:H_m\ge L,\ z_m\bmod q\in E\}
         = C_A V\,\frac{|E|}{q^N}+O(V M^{-c_0}).                    \tag{4}
$$
Here are details tying the congruences to the last point. Choose $0<\alpha<\min(\delta/3,e\delta/3)$. By the [no-collision argument](last-visit.md#the-part-of-the-tail-with-no-collisions), at most one visit per denominator lies in $[L,LM^\alpha]$. Visits beyond that range occur for $O(V M^{-e\alpha})$ denominators by the all-grid tail. Thus it suffices to count points in this first range, with that additive error. It also follows that changing to the exact-denominator convention is equivalent, up to this many exceptions, to retaining primitive $z_m$ among the unrestricted last points. Indeed any different last visits above $L$ on the same denominator require a visit beyond the range.

In a dyad starting at $D$ in the range use the full [scaled lattice](grid.md#2-why-just-one-projection-suffices)
$$
     (m,h,y)\mapsto\left(m/M,h/(MD),(y-p'h-ma')/(MD^{-\beta})\right)
$$
of covolume $1/V(D)$, where $V(D)=M(R/D)^e$. Its last minimum is $O(M^{-2b})$ for sufficiently small $b$, uniformly in these dyads. The region in the scaled coordinates is
$$
            (s,st,s t^{-\beta}z),\qquad
                      1\le s\le2,\quad 1\le t<2,\quad z\in A.
$$
Its boundary has a neighborhood of thickness $r\le1$ of volume $O(r)$, also on a partial last dyad. In any fixed residue class modulo $q$ the lattice is translated and dilated by $q$. Tiling by its cells gives main term $V(D)/q^N$ times volume with error $O(V(D)q^{-N} M^{-b})$. Sum over classes, then dyads, and integrate the volume, using the Jacobian $s^n t^{-1-e}$. Extending the integral to infinity costs $O(V M^{-e\alpha})$. The [sublevel expansion](last-visit.md#the-actual-cubic-objective) permits sandwiching by fixed ellipsoids differing in volume by $O(L^{-1/2})$, giving (4) also in that case.

## 3. Two coordinates cannot share a large prime often

For every fixed $\theta>0$ the number of the unrestricted last points above $L$ with a pair of coordinates divisible by some prime $p>M^\theta$ is $O(V M^{-c_1})$ for a $c_1>0$. In particular this controls primes larger than the denominator itself.

Use the preceding dyads and enlarge the scaled region to a fixed ball. Choose a **basis** $v_i$ of the scaled lattice with lengths comparable to its successive minima $\lambda_i$ in order. To recall the elementary argument, take a shortest primitive vector, project to its orthogonal complement and use induction there. The $j$th projected minimum is at most $\lambda_{j+1}$. Lift the projected basis with longitudinal components at most $\lambda_1/2$. This gives the upper length bounds and a basis. Its determinant and Minkowski's second theorem give the matching lower bounds.

In this basis the candidate labels lie in a box $|k_i|\le C/\lambda_i$ by Cramer's rule. The box has $O(V(D))$ integer labels and all its side lengths are at least a fixed multiple of $M^{2b}$. The original integer entries are given by a unimodular integral matrix on $k$. Its coefficients and the side lengths are bounded by fixed powers of $M$, by inversion of the displayed scaling and the lower bound on a nonzero scaled vector from that inversion.

Fix two rows $A,B$ of the unimodular matrix. For a prime dividing both readings choose an index $i$ with $A_i$ a unit modulo $p$, possible since the row is primitive. On fixing all the other coordinates, the prime divides
$$
                         (A_i B-B_i A)\cdot k .
$$
The expression is independent of $k_i$ and is a nonzero linear form for each index considered. The slices on which it is zero cost a fraction $O(M^{-2b})$ of the box by solving for another coordinate. Otherwise its value, polynomially bounded in $M$, has $O_\theta(1)$ prime divisors above $M^\theta$. Each such prime allows one residue for $k_i$, a fraction $O(M^{-\theta}+M^{-2b})$. Summing over indices, pairs and dyads proves the claim. There is no uniform bound assumed on the entries of a change of lattice basis independent of $M$.

## 4. Sieve the coordinates together

For (1) a bad prime divides at least two coordinates. On a uniform residue tuple its probability is
$$
                  g(p)=1-(1-1/p)^N-Np^{-1}(1-1/p)^{N-1}
                                      \ll_N p^{-2}.
$$
Extend $g$ multiplicatively to squarefree integers. Take $Z=M^\theta$ with $2\theta<\min(b,c_0)$. Primes above $Z$ are handled by §3. In inclusion-exclusion for the smaller primes stop a branch at the first product exceeding $Z$. The omitted difference is bounded by the sum of the counts for those squarefree products between $Z$ and $Z^2$, since the remaining undeveloped factors are indicators between zero and one. Each product occurs at most once in a fixed prime order. Apply (4) to these and the retained products. The error is
$$
          O\left(V Z^2 M^{-c_0}+V\sum_{q>Z}\mu^2(q)g(q)\right)
                    \ll V(Z^2 M^{-c_0}+Z^{-1/2}),
$$
by convergence of the Euler product for $\sum \mu^2(q)g(q)q^{1/2}$. This proves (1). The product is positive. The same argument for primes dividing all coordinates has $g(p)=p^{-N}$ and gives the primitive factor $1/\zeta(N)$.

For (2) take a bad prime to divide at least one coordinate, now with $g(p)=1-(1-1/p)^N$. Put $Z=M^\eta$. In each nonempty band
$$
                     Z^{2^{-j-1}}<p\le Z^{2^{-j}},\quad j\ge0,
$$
let $X_j$ count bad primes, $P_j=\mathbf1_{X_j=0}$ and take the least even $k_j\ge K+j$ for a large fixed $K$. Set
$$
 U_j=\sum_{i=0}^{k_j}(-1)^i\binom{X_j}{i},\qquad
 E_j=\binom{X_j}{k_j+1}.
$$
Bonferroni gives $0\le P_j\le U_j\le P_j+E_j$. Thus the product of the $P_j$ lies between $\prod U_j$ and $\prod U_j-\sum_j E_j\prod_{i\ne j}U_i$.

In the independent residue model the mean $\mu_j$ of $P_j$ is bounded below by a positive constant depending only on $N$, by Mertens' theorem on the bands. The mean of $E_j$ is at most $C_N^{k_j+1}/(k_j+1)!$ by the bounded sum of $g(p)$ in each band. Choose $K$ so $\sum_j\mathbb E E_j/\mu_j<1/2$. Independence across the bands shows both bounds have means comparable to
$$
                  \prod_j\mu_j=\prod_{p\le Z}(1-1/p)^N
                                   \asymp (\log M)^{-N}.
$$
In either expansion every modulus is at most $Z^{2K+6}$ since $\sum_{j\ge0}(K+j+2)2^{-j}=2K+6$. Each occurs at most once per product. Choose $\eta$ so $\eta(2K+6)<\min(b,c_0)/2$. Applying (4) termwise, even with the $O(\log\log M)$ bands, costs a power saving. Remove tuples sharing a prime above $Z$ by §3. This proves (2). Pairwise coprimality implies primitivity, so the earlier collision comparison transfers both counts to the exact-denominator convention. The coordinates are polynomially bounded, and the lower threshold on their prime factors bounds their total multiplicity.

## 5. Independent normal fluctuations

We include the argument for all three samplings, unrestricted, primitive, and pairwise coprime. For a mixed moment of total order $k$ truncate the prime counts at $Y=M^\xi$ for a sufficiently small fixed $\xi>0$ depending on $k$. Test any list of at most $k$ events $p\mid z_{m,i}$ with $p\le Y$.

In the unrestricted sample (4) gives their independent-prime model probability up to a power error. For the conditioned samples repeat the inclusion-exclusion in §4 with bad primes dividing all or at least two coordinates, inserting these fixed events in every term. The modulus is now at most $Y^k Z^2$ with $Z=M^\theta$ as in the proof of (1), and the same tail estimate holds since intersecting with extra events can only reduce the counts. In the model the primes at most $Y$ therefore have the corresponding **locally conditioned** tuple laws, independently across primes. More explicitly choose $2\theta<\min(b,c_0)/2$ first. The errors from §3, (4), the stopped expansion and the discarded heights are $O(M^{-c_2})$ in normalized counts for some fixed $c_2>0$ as long as $\xi k<b-2\theta$. Choose also $\xi<\theta$ and $\xi k<c_2/2$. Normalizing by the positive densities proves the comparison even after summing the $O(Y^k)$ terms in the expanded moment, including any fixed powers of $\log\log M$.

In all three independent-prime models the mean of each divisibility indicator is $1/p+O_N(p^{-2})$, and off-diagonal covariances at a prime are $O_N(p^{-2})$, by uniform residue counting. Thus total means and diagonal variances are $\log\log M+O_{N,\xi}(1)$ and off-diagonal covariances are bounded. Every joint cumulant of fixed order at least three is $O_{N,k}(1/p)$ at each prime, since every nonempty product of indicators has expectation $O_N(1/p)$. Independence and normalization make the higher cumulants tend to zero. This proves convergence of all mixed moments to the independent normal law. Removing the cutoff changes each count by $O_\xi(1)$ by the polynomial size bound. For a given moment use the same cutoff with the preceding choices made through twice its order, so the bounded perturbations after normalization are harmless by Hölder's inequality. Moment determinacy of the normal law finishes (3).

The [finite checks](check_prime_factors.py) verify the local counts, the band bounds and the elimination on a changing unimodular basis.
