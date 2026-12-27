# A longer prime tail from coincidences of rational phases

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The prime-grid law](prime-grid.md#1-the-two-ranges) · [The fixed shifted nonic](../general/triangle.md#1-what-persists-at-rank-six)

## 1. The range

At each fixed rational orthant sublevel above $-3/8$ for the shifted $2,3$ triangle, the largest height on grids of **prime** denominator in $[M,2M]$ is at least
$$
                             M^{4+1/12-o(1)}.
$$
This includes $f\le1/4$. The [earlier individual phase estimate](prime-grid.md#2-avoiding-rationals-as-well-as-integers) reached $M^{4+2/45-o(1)}$. The gain comes from counting the exceptional Fourier modes together.

**Theorem 1.** Under the hypotheses of [Theorem 2 on prime grids](prime-grid.md#1-the-two-ranges), replace its two bounds on $\kappa$ by
$$
         e\kappa<\min\left\{\frac18,\ \frac{1}{n+2},
                                      \frac{1+\beta}{ne}\right\}.       \tag{1}
$$
Then for every fixed $0<\delta<\kappa$ and $M^\delta\le\tau\le M^\kappa$ there is a fixed $c>0$ with
$$
 \Pr_p(H_m\ge R\tau)
    = \frac{\operatorname{vol}(A)}{e}\tau^{-e}
      \mathbb E_p(m/M)^n\,(1+O(M^{-c})).
$$
Here $p=(1,p')$ has $n\ge2$ rationally independent real algebraic coordinates, $a=(0,a')$ is algebraic, and $a+\mathbb R p$ has no rational point. The width is $T^{-\beta}$ with $e=(n-1)\beta-1>0$, $R=M^{n/e}$, $A$ is a box or solid ellipsoid with interior, and $H_m$ is the last $T=x_0\ge2$ on the grid $m^{-1}\mathbb Z^n$ with $T^\beta(x'-Tp'-a')\in A$. The probability and mean sample the primes in $[M,2M]$. The formula allows least denominators and the [actual cubic window](last-visit.md#the-actual-cubic-objective) just as in the earlier theorem. For $n=6$, $\beta=1/2$, we have $e=3/2$ and (1) gives every $\kappa<1/12$. The number of primes in the tail is then of order $M\tau^{-e}/\log M$.

Classical Schmidt suffices with ineffective thresholds. Effective thresholds in the lattice estimates use the [effective linear exceptions](../general/diagonal.md#1-a-uniform-statement-for-arbitrary-scales) from OpenAI's Theorem A.

## 2. The cost of four denominators

Suppose a finite set of $K$ distinct positive integers of size $M^{O(1)}$ supplies the denominators of reduced fractions in
$$
                  b_1/q_1+b_2/q_2=b_3/q_3+b_4/q_4 .
$$
Then the number of possible **ordered denominator tuples** is at most $K^2 M^{o(1)}$. Indeed each prime power in one denominator occurs in at least one other. Otherwise the unique term with the largest power of that prime in its denominator survives alone upon clearing by the least common multiple and reducing modulo that prime.

For every prime $p$ and $j\ge1$ with $p^j$ dividing at least one denominator, put one copy of $p$ into a factor $d_S$ indexed by the set $S$ of positions where $p^j\mid q_i$. Then
$$
                    q_i=\prod_{S\ni i}d_S,\qquad |S|\ge2.
$$
The tuple is encoded injectively by the factors. The projection onto those with $i\in S$ has at most $K M^{o(1)}$ possibilities by the divisor bound, since there are just seven such subsets. Each factor appears in at least two projections. By the entropy covering inequality, the square of the number of encodings is at most the product of the four projection sizes. To see this, take the uniform distribution on the encodings and order the factors. In the chain rule for each projection, conditioning on all earlier factors can only decrease each conditional entropy. Summing over the four projections therefore gives at least twice the full entropy. This proves the bound, including repeated denominators.

## 3. One direction for each denominator

Choose $\kappa_1>\kappa$ still satisfying (1), $u=e\kappa_1$, and put
$$
 b=\min\left\{\frac{1-u}{n+1},\frac{(1+\beta)/e-u}{n-1}\right\}>u,
   \qquad 2u<\sigma<\min\{1/4,2b\}.
$$
Take $1\le\rho\le M^{\kappa_1}$. In the [dual description](prime-grid.md#2-avoiding-rationals-as-well-as-integers) set
$$
 L=R\rho,\quad H=ML,\quad E=ML^{-\beta},\quad D=\rho^e\le M^u,
 \quad v=(0,-a'/E),\qquad
 \Gamma_\rho^*=\{(H r\cdot p,E r'):r\in\mathbb Z^n\}.
$$
Thus $HE^{n-1}=D^{-1}$. Write $\theta_\xi=\xi\cdot v$ for $\xi\in\Gamma_\rho^*$. For $0\le z\le\sigma$ use the lattice
$$
       \Lambda_z=\{(M^{1-z}(k-\theta_\xi),\xi):
                      k\in\mathbb Z,\ \xi\in\Gamma_\rho^*\}.
$$
Its first minimum satisfies, uniformly,
$$
 \lambda_1(\Lambda_z)\ge M^{b-z/(n+1)-o(1)},\qquad
 \lambda_1(\Gamma_\rho^*)\ge D^{-1/n}M^{-o(1)} .                    \tag{2}
$$
For the first bound repeat the [dual product proof](prime-grid.md#2-avoiding-rationals-as-well-as-integers) with first coordinate scale $M^{1-z}$. In dimension $j\le n+1$ when both leading forms are retained the scale product is at least $M^{1-u-z}$. With just the first retained and $r\ne0$ we have $j\le n-1$ and scale product at least $M^{(1+\beta)/e-u}$. When $r=0$ the length is at least $M^{1-z}$. These suffice with any fixed power loss by the same descent through rational exceptions. The second bound is unchanged.

Consider the nonzero modes $|\xi|\le M^\eta$ where $\eta>0$ is small. Count the ones with a reduced fraction satisfying
$$
                 q\le M^\sigma,\qquad Y=M|q\theta_\xi-k|\le 2M^\sigma.
                                                                         \tag{3}
$$
For each mode keep just one such fraction. Group by dyadic $Q\le q<2Q$ and $P\le\max(q,Y)<2P$. Thus $P\ge Q$. Choose $z=\log_M(P/Q)$, allowing $O(1/\log M)$ rounding of the endpoints in (2), which changes lengths by at most a constant. The vectors
$$
                 (M^{1-z}(k-q\theta_\xi),q\xi)
$$
in $\Lambda_z$ have length $O(Q M^\eta)$.

For any one $q$ within this group the vectors are collinear. Otherwise choose two independent ones with numerators $k_1,k_2$. Two pairs in $\{0,\dots,\lceil\sqrt q\rceil\}^2$ give the same linear combination of the numerators modulo $q$. Take the difference of the combinations of the two vectors and divide by $q$. This gives a nonzero vector in $\Lambda_z$ of length $O(\sqrt Q M^\eta)$. But
$$
               \tfrac12\log_M Q+z/(n+1)
                      \le\tfrac12\log_M P\le\sigma/2+o(1)<b
$$
contradicts (2) for small $\eta$.

## 4. Count the modes that are close to rationals

In the free group $\mathbb Z\times\Gamma_\rho^*$ write $(k,\xi)=d(k_0,\xi_0)$ with $d$ a positive integer and $(k_0,\xi_0)$ primitive. The preceding collinearity shows that in one $Q,P$ group there is just one primitive pair up to sign for each occurring denominator. Fix a sign convention, changing both entries if needed so that the first nonzero coordinate of $\xi_0$ is positive. This can cost a factor two in the count. The fraction $k_0/q$ is still reduced.

Split again by $B\le d<2B$ dyadically. Here $d$ is polynomially bounded by (2). The primitive frequencies in such a group have length at most $M^\eta/B$, and satisfy
$$
                    |\theta_{\xi_0}-k_0/q|\le 2P/(M Q B).
$$
The frequency determines the fraction since distinct reduced fractions of denominators less than $2Q$ differ by at least $1/(4Q^2)$. Thus the distinct primitive frequencies in this group correspond bijectively to their denominators.

Every additive relation $\xi_1+\xi_2=\xi_3+\xi_4$ among these primitive frequencies gives the same exact relation on their four rational approximations. The rational difference has absolute value $O(P/(M Q B))$, and if nonzero has size at least $(2Q)^{-4}$. This is impossible since $P Q^3\ll M^{4\sigma}$ and $4\sigma<1$.

If there are $K>0$ primitive frequencies in the group, their additive energy is therefore at most $K^2 M^{o(1)}$ by §2. On the other hand their pair sums have at most
$$
                     D M^{n\eta+o(1)}B^{-n}
$$
possible values by packing in $\Gamma_\rho^*$ using (2). The radius $M^\eta/B$ is at least the first minimum since the group is nonempty. Cauchy–Schwarz on the pair counts gives
$$
        K^4\le K^2 D M^{n\eta+o(1)}B^{-n}.
$$
Multiplying by $O(B)$ for all the original modes costs no net power of $B$ since $n\ge2$. Summing the dyadic groups proves
$$
       \#\{\xi:0<|\xi|\le M^\eta,\ (3)\}
                 \le D^{1/2} M^{n\eta/2+o(1)} .                    \tag{4}
$$

## 5. Prime sums and the tail

Let $S(\theta)$ be the supremum over intervals $I\subseteq[M,2M]$ of
$|\mathbb E_p \mathbf1_I(m)\exp(2\pi i m\theta)|$. For a reduced approximation $|\theta-k/q|\le q^{-2}$ use [Vaughan's estimate and partial summation](prime-grid.md#2-avoiding-rationals-as-well-as-integers),
$$
            S(\theta)\le M^{o(1)}
                    (q^{-1/2}+M^{-1/5}+(q/M)^{1/2}).
$$
Choose the reduced approximation by Dirichlet with denominator at most $\lfloor M^{1-\sigma}\rfloor$. If $q>M^\sigma$ this gives $S\le M^{-\sigma/2+o(1)}$. Otherwise (3) holds. In this case one has
$$
                  S(\theta)\le M^{o(1)}\max(q,Y)^{-1/2}.            \tag{5}
$$
For $Y\le q$ this is the same estimate. For $Y>q$ use Dirichlet again with denominator at most $\lceil2M/Y\rceil$. Its reduced fraction $k'/q'$ has $|q'\theta-k'|\le Y/(2M)$ and must be different from $k/q$. Hence
$$
                1\le |q'k-qk'|\le q'Y/M+qY/(2M),
$$
which yields $q'\asymp M/Y$. Vaughan at $q'$ gives (5).

By (2) at $z=0$, $\max(q,Y)\ge M^{b-\eta-o(1)}$ in (3). Using packing for all modes and (4) for the exceptional ones gives
$$
 \sum_{0<|\xi|\le M^\eta} S(\theta_\xi)
    \le D M^{-\sigma/2+n\eta+o(1)}
       +D^{1/2} M^{-b/2+(n+1)\eta/2+o(1)} .
$$
Both terms save a fixed power even after multiplication by $M^{\eta/3}$, taking $\eta$ small enough. The strict inequalities used here are $2u<\sigma$ and $u<b$.

Now use the [smoothing argument](prime-grid.md#3-smooth-the-projected-set) for one dyad. There are $O(M^{\eta/3})$ intervals and each Fourier coefficient is $O(1/D)$. The last display gives total discrepancy $O(M^{-c}/D)$, exactly the estimate needed there. The high frequencies and boundary layer are unchanged. The [dyadic summation and no-collision argument](prime-grid.md#4-the-prime-tail) apply since (1) leaves a fixed power below the all-grid maximum. Indeed the full ratio to $R$ is $M^{1/e}$ and the possible projected ratios for $j<n$ with $e_j=(j-1)\beta-1>0$ are $M^{(n-j)(1+\beta)/(e e_j)}$. Both exponents exceed $\kappa_1$. This proves Theorem 1.

The [checks](check_fixed_prime.py) enumerate small denominator relations and verify the numerical bounds in dimension six. This method still needs $P Q^3=o(M)$ to keep four-term relations exact. It leaves a gap to $M^{14/3+o(1)}$ on primes.
