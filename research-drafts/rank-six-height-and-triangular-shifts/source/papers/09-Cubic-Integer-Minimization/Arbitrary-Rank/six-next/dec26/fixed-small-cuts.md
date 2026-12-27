# A numerical algebraic restriction when a determinant is small

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The fixed triangle](fixed-height.md#an-explicit-width) · [Integer checks](check_fixed_small_cuts.py)

## The three exceptional sets

Use $a^3=2,b^3=3$ with positive roots, $U=(n,X,Z,Y,V,W)$ and the fixed cubic $f$ of the [integer formula](fixed-mixed.md#keep-the-mixed-edge). Write $t=n-1/2$. Choose one of the three integral polynomials
$$
 Q=XZ-2(n-1)t,\qquad Q=2YV-6nt,\qquad Q=2XY-2tW .
$$

**Theorem.** Fix an integer $|k|\le36$ and one $Q$. There is a computable finite list of integral polynomials $R$ of degree at most 4000 with the following properties.

* Each $R$ restricts to a nonzero function on **every** fibre $36f=k,\ Q=j$ with $j$ integral. Each of these fibres is geometrically integral.
* On $36f=k$ the list has linear rank at least $7\cdot10^9$ over $\mathbb Q$.
* Every nonnegative integer point with
$$
     n>10^{1\,000\,000},\qquad 36f=k,\qquad f\le1/4,\qquad
                            |Q|\le 2 n^{1/5}                         \tag{1}
$$
satisfies **all** the equations
$$
              R(U)=0,\qquad (df\wedge dR)(U)=0.                     \tag{2}
$$

The height threshold is the endpoint of the [twenty-row check](fixed-height.md#exact-points-through-a-million-decimal-places-in-the-height). The range of $k$ covers all later visits by the [sublevel estimates](fixed-height.md#an-explicit-width). Indeed their $M$ is eventually at most $1/3$, giving $f\ge-1$ at these heights. The result gives a proper algebraic exceptional set even after specifying the value of the small determinant. It does not rule out points on that set or points with all three determinants larger. The list is computable by finite linear algebra and enumeration. Its dimensions are very large. The checker verifies the counts and estimates without constructing the list.

## Local coordinates and the coefficient bound

Let $\sigma=1/(6t)$. Write the actual normalized entries divided by $t$ as
$$
 \mathsf X=1-2\sigma+x,\quad \mathsf Z=1-\sigma+z,\quad
 \mathsf Y=1+2\sigma+y,\quad \mathsf V=1+\sigma+v,\quad
 \mathsf W=1+w .
$$
For example $X=a t\mathsf X$. The lower-case errors other than $\sigma$ have magnitude at most $3t^{-3/2}$ by the width estimate. Use $q$ as a new variable, with the indicated substitution, denominator $L$ and last variable $u$.

| $Q$ labelled by its product | $q$ | substitution | $L$ | variables in order |
|---|---|---|---|---|
| $XZ$ | $Q/(2t^2)$ | $\mathsf Z=(1-3\sigma+q)/\mathsf X$ | $\mathsf X$ | $\sigma,x,y,v,q,w$ |
| $YV$ | $Q/(6t^2)$ | $\mathsf V=(1+3\sigma+q)/\mathsf Y$ | $\mathsf Y$ | $\sigma,x,z,y,q,w$ |
| $XY$ | $Q/(2ab t^2)$ | $\mathsf W=\mathsf X\mathsf Y-q$ | $1$ | $\sigma,x,z,y,q,v$ |

In all cases $|q|\le2t^{-9/5}$. The local equation $F=L^3(f-k/36)/t^3$ is the polynomial given by $L^3$ times
$$
\begin{aligned}
 &(1-3\sigma)^3+\mathsf X^3+2\mathsf Z^3+\mathsf W^3+
     2\mathsf V^3+\mathsf Y^3+(1+3\sigma)^3\\
 &\quad-3\big((1-3\sigma)\mathsf X\mathsf Z+
              \mathsf Z\mathsf W\mathsf V+(1+3\sigma)\mathsf Y\mathsf V\big)
              -27(1+3\sigma)\sigma^2-6k\sigma^3 .
\end{aligned}
$$
Assign the six weights and radii
$$
 \omega=(10,15,15,15,18,15),\qquad
 \rho=(1/50,1/300,1/300,1/300,1/300,1/6).
$$
The coefficient norm is $\|P\|_\rho=\sum_m|P_m|\rho^m$. Set $A=3,3,6$ respectively. In $F=A u^2+T$ all coefficients are integers and
$$
        \|T\|_\rho<A\rho_u^2,\qquad
        \omega\cdot m\ge30,\qquad \omega\cdot m-10m_u\ge15           \tag{3}
$$
for every monomial of $T$. These are [direct expansions](check_fixed_small_cuts.py), and checking $k=\pm36$ suffices by linearity and convexity.

Use $d=4000$ and $K=40045$. Replace occurrences of $u^2$ by $-T/A$ until every term of weight below $K$ has $u$-degree at most one. Keep all terminal terms, including the high ones. Weight never decreases and the quantity $\omega\cdot m-10m_u$ increases by at least five. Thus a path of replacements has length at most 8010. The norm does not increase. Work with individual monomials, so this defines a linear reduction.

For clarity, if a polynomial is a multiple of $F$, its reduced terms below any prescribed weight vanish. Otherwise at the first surviving weight the reduced part would be a nonzero multiple of the weight-30 part of $F$, which has $u$-degree two and constant leading coefficient. This contradicts $u$-degree at most one. Here the initial form of a product is the product of the initial forms. Consequently the same reduction can be used to compare two representatives of an identity modulo $F$ at any cutoff.

## The integer linear system

Use the monomials $B$ of total degree at most $d$ in the original entries, with exponent at most two on the original coordinate corresponding to $u$. These are independent modulo $36f-k$ because the cubic in that coordinate has nonzero constant leading coefficient. Write
$$
                           B^\natural=L^d t^{-d}B.
$$
After substitution this is polynomial. The factors $6\sigma L,(1+3\sigma)L$ and $L$ times each of the five displayed normalized entries have norm at most $4/3$ by direct expansion. The remaining factor is a monomial in $a,b$. Reducing it to a basis monomial $a^i b^j$, $0\le i,j\le2$, costs an integer factor at most $3^d$. Thus in its single basis component $B^\natural$ has norm at most $4^d$.

Ask that the reduced sum have zero coefficients at weights below $K$. Use rational equations in all nine basis components. There are
$$
 \begin{aligned}
 N&=\binom{d+6}{6}-\binom{d+3}{6}
       =25\,664\,066\,702\,676\,401\qquad\text{columns},\\
 J&=9\sum_{i<K}[z^i]\frac{1+z^{15}}
            {(1-z^{10})(1-z^{15})^3(1-z^{18})}
       =25\,517\,091\,876\,469\,380\qquad\text{rows}.
 \end{aligned}
$$
Clear denominators by $6^{8010}$. Since $1/\rho_i\le50^{\omega_i/10}$, the absolute values of the integer entries are at most
$$
               6^{8010}50^{4005}4^d<10^{15500}.                 \tag{4}
$$
The dimension gain comes from using weight 18 for the determinant, while the other error coordinates still have weight 15.

Set $h=3\,000\,000$, $B_0=10^h$. The image of the integer box $[0,B_0]^N$ contains at most $10^{(h+15520)J}$ vectors by (4). Some fibre contains more than $B_0^{141\cdot10^{11}}$ points, since
$$
                  h(N-141\cdot10^{11})>(h+15520)J .
$$
In fact that fibre contains more than $(B_0+1)^{141\cdot10^{11}}$ points, by using $(B_0+1)^N$ for the box count. An affine subspace of dimension $r$ contains at most $(B_0+1)^r$ such points by projection onto $r$ independent coordinates. Differences give more than $141\cdot10^{11}$ independent integral polynomials $P$ of coefficient height at most $B_0$ with all the required cancellations.

## Removing all whole fibres

For each $P$, divide out every factor $Q-j$ with $j\in\mathbb Z$, with full multiplicity, obtaining $R$. This is ordinary polynomial division. Each such factor is primitive, irreducible and independent of the original coordinate corresponding to $u$. Indeed the equation $Q=j$ is primitive linear in one of its product variables or in $W$. The factors can be found by factorization and comparison. Alternatively, if $P$ is divisible by $Q-j$, specialization at any integer point where $P$ is nonzero bounds $|j|$ by $|Q|+|P|$ evaluated there.

No cancellation is lost. If $m$ factors were removed and $q=Q/(\lambda t^2)$, then
$$
              (6\sigma)^{2m}P^\natural
                    =\prod_j\big(\lambda q-36j\sigma^2\big)R^\natural .
$$
The factors on the right have leading term $\lambda q$ of weight 18. They and $\sigma$ are independent of $u$. If the reduced form of $R^\natural$ had a first nonzero term of weight $b<K$, that side would have a nonzero reduced term of weight $b+18m$, since multiplication by $q^m$ preserves the bound on $u$-degree. The other side has no term of weight below $K+20m$. This is impossible by the uniqueness at low weights proved above.

The coefficients of $R$ are bounded in magnitude by $10^{3\,010\,000}$. To see this, apply multiplicativity of Mahler measure and the lower bound one for the measure of a nonzero integral polynomial. In each variable the coefficient estimate from the root factorization costs at most two to the degree in that variable. Applying the univariate estimate successively under the logarithmic integrals gives a bound of $2^{5d}$ times the measure for each coefficient of each of the three original $u$-coordinate slices of $R$. The corresponding slices of $P$ have measure at most $N B_0$ when nonzero. This proves the bound since $2^{5d}N<10^{10000}$.

Each $P$ is a linear combination of $Q^iR$ for $0\le i\le d/2$. Thus the rank on the level of the resulting list of $R$ is at least $141\cdot10^{11}/2001>7\cdot10^9$.

For the fibre assertion, reduce first by $Q-j$. The level is monic up to a scalar in the original coordinate corresponding to $u$. Hence a polynomial of degree at most two in that coordinate can vanish identically in the quotient ring only if all its slices are divisible by $Q-j$. This was excluded. We check geometric integrality as well. Use entries normalized by $a,a^2,b,b^2,ab$ respectively, **without dividing by $t$**, denoting them by $\bar X,\bar Z,\bar Y,\bar V,\bar W$. Over the fraction field of the base $Q=j$ with the last coordinate omitted, the cubic would have a rational root if reducible. A root is polynomial in any free variable in which the coefficients are polynomial, by monicity.

* For $XZ$, eliminate $\bar Z$. The root $\bar W$ must be linear in $\bar Y$, of the form $-\zeta\bar Y$ for $\zeta^3=1$ by the cubic and quadratic coefficients. The linear coefficient then requires $\zeta\bar Z=n$, impossible.
* For $YV$, eliminate $\bar V$. A root $\bar W=-\zeta\bar X$ would require $\zeta\bar V=n-1$.
* For $XY$, eliminate $\bar W$. The cubic and quadratic coefficients in $\bar Z$ force $\bar V=-\zeta\bar Z-\bar W/(2\zeta)$. The linear coefficient then requires $\zeta n\bar Y=(n-1)\bar X$.

All contradictions are identities in independent variables. The monic quotient embeds into its extension to the fraction field, giving geometric integrality.

## Evaluation and the first derivatives

Write $S$ for the entire terminal reduction of $R^\natural$, so $S=R^\natural$ on $F=0$. Every term has weight at least $K$, and
$$
              \|S\|_\rho\le N 4^d 10^{3\,010\,000}.
$$
At a point (1), in local coordinates $\xi$ one has
$$
           |\xi_i|\le \rho_i\,2^{\omega_i}t^{-\omega_i/10},
                    \qquad 1/2\le L\le2 .
$$
Therefore
$$
                |S|\le N4^d 10^{3\,010\,000} 2^K t^{-K/10}.        \tag{5}
$$

Here are derivative estimates to make explicit why one more order is available. Every terminal monomial has ordinary degree below $10^5$. This follows from initial degree at most $2d$, at most 8010 replacements and degree at most six for $F$. The coordinate functions satisfy
$$
 |\partial_{U_j}\sigma|\le t^{-2},\qquad
 |\partial_{U_j}\xi_i|\le100/t\quad(\xi_i\ne\sigma).
$$
For $q$ use its quotient definition and $|U_j|\le4t$. Differentiating a monomial thus costs at most $10^{11} t^{4/5}$ times its bound in (5), using $\omega_i\le18$ and $1/\rho_i\le300$. These estimates apply to the expression in the ambient coordinates, without differentiating an error bound along points.

Take the polynomial differential operators
$$
           D_{ij}=\partial_{U_j}(36f)\,\partial_{U_i}
                           -\partial_{U_i}(36f)\,\partial_{U_j}.
$$
Their coefficients have absolute values below $10^6\sqrt t$ at the point. For example the gradient of $f$ on the shifted centre is constant in $t$ by stationarity. Directly, in each norm triple the linear term in $t$ of the derivative in an entry of offset $c$ is $3t(2c-c'-c'')$. Consecutive offsets are equally spaced, and these terms cancel at shared endpoints. The constant terms are bounded by 100 per triple. Changing each normalized entry by at most $3/\sqrt t$ in those quadratic derivatives gives the claimed bound even after multiplying by 36.

The identities $R=t^d L^{-d}S$ and $D_{ij}R=D_{ij}(t^d L^{-d}S)$ hold on the level since $D_{ij}$ kills the level equation. Including differentiation of the prefactor, both $|R|$ and $|D_{ij}R|$ are at most
$$
  10^{20}2^d N4^d 10^{3\,010\,000}2^K\,t^{d-K/10+13/10}
                  \ <\ 10^{3\,027\,000}t^{-16/5}<1 .
$$
They are integers, proving (2). $\square$

The [checker](check_fixed_small_cuts.py) uses SymPy and integer arithmetic. Run `leancap-run python3 -B check_fixed_small_cuts.py` from this directory. In the same count, replacing $1/5$ by $\delta$ changes the leading ratio of equations to unknowns to $9/((3/2)^4(2-\delta))$. It is below one precisely for $\delta<2/9$. The numerical choices here use the slack at $1/5$ to bound coefficients and one derivative.
