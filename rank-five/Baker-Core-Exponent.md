# Explicit exponents for principal complex logarithms

## Comparison with the published complex estimate

Write $S=\{i:z_i\ne0,\ a_i\ne1\}$, $k=|S|$, $D=[\mathbb Q(a_i:i\in S):\mathbb Q]$, and $B=2+\sum_i|z_i|$. The nonzero form assumption gives $k\ge1$, $D\ge1$ and $B\ge3$. In particular $B$ exceeds every coefficient magnitude, including the small-coefficient case. The explicit Baker–Wüstholz theorem, as stated in Heuberger, Pethő and Tichy, Theorem 2.1, gives
$
 \log|\Lambda|>-18(k+1)!\,k^{k+1}(32D)^{k+2}\log(2kD)
 \left(\prod_{i\in S}\max\{h_{\rm abs}(a_i),|\log a_i|/D,1/D\}\right)\log B .
$
Use the principal complex logarithm for each selected value. Each remaining argument is algebraic and different from zero and one. The argument $-1$ is allowed and has logarithm $i\pi$. The field degree in the modified heights is the actual degree $D$, including when distinct entries lie in the same field. The product of the degrees of the active minimal polynomials is an upper bound for $D$. [Published statement, pp. 97–98](https://www.dml.cz/bitstream/handle/10338.dmlcz/120521/ActaOstrav_06-1998-1_12.pdf#page=6)

Under $\mathrm{Described}(a,d,h)$, every numerator magnitude and positive denominator of the monic rational minimal polynomial is at most $2^h$. For a polynomial of degree $e$, the least common multiple of the lower coefficient denominators divides their product, which is at most $2^{eh}$. Clearing that least common multiple gives the primitive integral representative. A common divisor of all its coefficients would give a smaller common denominator. The normalized Weil height uses its leading coefficient and all conjugates with multiplicities, divided by $e$. The checked root bounds for the polynomial and its reverse give $h_{\rm abs}(a)\le3h+1$ and $|\log a|\le 2h+5$. Thus every modified height is at most $A=4(d+2)(h+2)$. Since $A\ge1$, the product of the $k$ modified heights is at most $A^n$.

Put $R=64(n+2)(d+1)^{n+1}$. The active degree satisfies $D\le(d+1)^n$, and $18,k+1,32D,2kD\le R$. Consequently $(k+1)!\le R^{k+1}$, $k^{k+1}\le R^{k+1}$, and $\log(2kD)\le R$. The published constant is at most $R^{3k+6}\le R^{4(n+3)}$. Exponentiating gives $1\le B^{E_{\rm BW}}|\Lambda|$ with $E_{\rm BW}=R^{4(n+3)}A^n$. This is the function now named `bwExponent`. An empty list or degree bound zero cannot yield a nonzero form on described inputs. Height zero is included. `CubicFiveBakerWustholzComparison.principalLower_of_complexLogEstimate` proves this comparison.

## Exponent proved by the archived auxiliary-function construction

Write $n$ for the number of logarithms, $d,h$ for the parameters of $\mathrm{Described}$ and $B=2+\sum|b_i|$. Put $d_0=\max(1,d)$ and consider a nonempty list. Multiplying each monic rational minimal polynomial by the product of the denominators of its at most $d+1$ coefficients gives integer coefficients bounded by $H=2^{(d+2)h}$. Its degree is positive on actual inputs and its leading coefficient is nonzero. Each root and the reciprocal of each nonzero root have absolute value at most $1+H$ by the Cauchy bound applied in both directions. Hence a principal logarithm has norm at most $\log(1+H)+\pi$. For $\alpha\ne1$ its integer defining polynomial $P$ has $P(1)\ne0$ by irreducibility. Factoring it and singling out this root gives
$$
 |1-\alpha|\ge [H(2+H)^d]^{-1}.
$$
For $|\lambda|\le1$ we have $|\exp\lambda-1|\le e|\lambda|$. Therefore every nonzero principal logarithm satisfies $|\lambda|\ge [3H(2+H)^d]^{-1}$. Logs of norm above one satisfy it as well. These estimates show that the integer
$$
 M_b=100(n+1)(d+2)^3(h+2)
$$
bounds the sum of the norms of the logarithms in the source's sense $\sum|\lambda_i|$, bounds $\sum\log((d_i+1)H^3)$, and bounds $-\log|\lambda_i|$ for each nonzero log. For instance $\log H\le(d+2)h$, $\log(2+H)\le 2+\log H$, $\log(d+1)\le d+1$, and $\pi<4$. The case $\alpha=-1$ uses the actual principal value $i\pi$.

In Lean, `CubicBakerPolynomial.log_lower_of_equation` obtains the same budget by applying the proved integer-polynomial Liouville inequality to $X-1$, followed by an exponential estimate near zero. `CubicFiveBakerInput.data` packages that lower bound, the sum bounds and the integer equation required for each root.

In the core use $n$ additional algebraic coordinates, one for each integer $b_i$. They satisfy $X-b_i=0$ with degree $D_x=1$ and coefficients at most $B$. Set $g_0=0$ and let $g_i$ be the corresponding extra coordinate projection. Their coefficient budget is $G_0=1$. The degree sums of the base and extra coordinates are $E=0$ and $E_x=n$. Permute any nonzero coefficient into the last position to ensure $g_n(\theta)\ne0$. Such a coefficient exists for a nonzero form, including when some others vanish. Use $D=d_0^n$ for the upper bound on the product of the actual defining degrees.

The following are integer operations, including at $d=1$ and $h=0$:
$$
\begin{aligned}
 c&=8D+10,& J&=c(2n^2+2n)+2,& e_1&=c(n+1)+J+4,\\
 M&=4M_b+n+D+2,\\
 q&=\max\{2^{224},\,2176M^3 2^J,\,
       c(n+1)(8M+75)(6M)^{n+3}2^{J+1}\},\\
 A&=q^{c(n+1)},& U&=q^{e_1+1},&
 K_n&=2nDq^{cn},\\
 E_n&= U\{2[M+A+1+2n+D(D+n)]+4n+3Dn\}
             +3Dn+2U+2D(D+n).
\end{aligned}
$$
Indeed $2^{224}>e^{112}$. The three alternatives in $q$ dominate the three arguments of $\texttt{bakerQreq}$. In $\texttt{bakerCexp}$ replace $\log A$ by $A$, $\log D$ by $D$, $\log2$ by one and $\log G_0$ by zero. Substitution of the above $E,E_x,D_x,M_b$ gives exactly the displayed majorant $E_n$. The source's pointwise bounded-relation test uses $\texttt{bakerLpar}=2Dq^{cn}$. If every zero relation of total weight at most $K_n$ is trivial, every zero relation with coefficients bounded pointwise by $\texttt{bakerLpar}$ is trivial. This hypothesis also excludes $\alpha_i=1$, since its coordinate unit vector is a relation of weight one. All premises of the explicit core then hold and $1\le B^{E_n}\|\sum b_i\lambda_i\|$.

For arbitrary lists define $F_0=0$ and
$$
 F_n=\max\{E_n,(2K_n+2)(F_{n-1}+1)\}.
$$
The empty nonzero-form case is vacuous. In the induction step either the bounded-relation premise holds or there is a nontrivial exact integer relation $c$ of total weight at most $K_n$. Choose $r$ with $c_r\ne0$. On the list omitting $r$ use coefficients $b'_i=c_r b_i-b_r c_i$. The new form is $c_r$ times the old one and is nonzero. The coefficient sum is at most $2K_n\sum_i|b_i|$, so $2+\sum|b'_i|\le B(2K_n+2)\le B^{2K_n+2}$, using $B\ge2$ and $2^m\ge m+1$. Also $|c_r|\le B^{2K_n+1}$. The induction hypothesis gives $1\le B^{F_n}\|\sum b_i\lambda_i\|$. This covers repeated logs, zero coefficients and zero principal logs. For fixed list size and degree, $F_n$ is polynomially bounded in $h+1$; all exponents applied to $q$ are then fixed.

The optimizer now uses $\max(E_{\rm BW},F_n)$. `CubicFiveBakerLower.principalLower` proves the resulting uniform inequality, and `CubicFiveBakerExponent.exponent_single` propagates the change through the stopping-index bound for fixed degree and arity. The Baker–Wüstholz comparison preserves the original numerical option. The proof used by the unconditional optimizer is the independent auxiliary-function construction.

[Explicit Lean core and numeric definitions](https://github.com/mccorvie/riemann-masullo/blob/92d03a684e51c46cbe466ba47d71c1f8c3b335ac/RiemannMasullo/ForMathlib/NumberTheory/Transcendental/Baker/Explicit.lean) · [Parameter definitions](https://github.com/mccorvie/riemann-masullo/blob/92d03a684e51c46cbe466ba47d71c1f8c3b335ac/RiemannMasullo/ForMathlib/NumberTheory/Transcendental/Baker/Param.lean) · [HOL Light uniform theorem](https://github.com/jrh13/hol-light/blob/master/Baker/uniform.ml)
