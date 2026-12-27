# A degree-21 certificate for the nonzero product

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The two possibilities](fixed-mixed.md#keep-the-mixed-edge) · [The zero product](fixed-jets.md#1-exclusion-at-both-edges) · [Integer certificate](check_fixed_product.py)

## 1. The last height on the determinant locus

Use the [same integer coordinates and cubic](fixed-jets.md#1-exclusion-at-both-edges). In particular $t=n-1/2$ and $(x,z,y,v,w)=(X/a,Z/a^2,Y/b,V/b^2,W/(ab))$ with $a^3=2$, $b^3=3$. Put
$$
          U=X^2-(n-1)Z,\qquad J=XY-tW.
$$

**Theorem.** At level $f=1/4$ on the nonnegative integer orthant, $n$ is effectively bounded if **any one** of
$$
              XZ=2t(n-1),\qquad YV=3tn,\qquad XY=tW                \tag{1}
$$
holds.

The second is impossible by parity. The third is covered by the [degree-19 argument](fixed-jets.md#1-exclusion-at-both-edges). Under the first, the [integer product theorem](fixed-mixed.md#keep-the-mixed-edge) leaves only $J=0$ and $2UJ=X$ above a computable height. Here we exclude $2UJ=X$. Both signs of the two unit determinants in that theorem are treated together.

On $XZ=2t(n-1)$ and with $X\ne0$,
$$
        \frac{2UJ}{X}=2X^2Y-2XtW-2(n-1)ZY+Z^2W .
$$
This value is one in the remaining case. The resulting **cubic** equation on the integer point is essential to the calculation. No assertion about a polynomial tending to zero on the whole end of $f=1/4$ is used.

## 2. Integral local equations

Take
$$
 s=1/t=36\sigma,\quad L=1-s/2,\quad
 A=x/t=1-12\sigma+6\xi,\quad B=y/t=1+12\sigma+6\eta,
$$
$$
 H=v/t=1+6\sigma+3\theta,\qquad K=w/t=1+6\omega,\qquad z/t=L/A.
$$
Give $\sigma$ weight two and $\xi,\eta,\theta,\omega$ weight three. By the [sublevel expansion](fixed-mixed.md#keep-the-mixed-edge) their sizes are at most constants times the corresponding powers of $R=t^{-1/2}$. Put $\delta=6/(a^2 b)$ so $\delta^3=18$. Our equations become
$$
\begin{aligned}
 F&=\big(-1+3s-5s^3/8+A^3+B^3+K^3+2H^3
             -3(LK/A+(1+s/2)B)H\big)A^3+2L^3=0,\\
 G&=(A^3-L^2)(AB-K)-(\delta/12)A^2s^3=0 .
\end{aligned}                                                     \tag{2}
$$
In fact $F=A^3(f-1/4)/t^3$, and $G=0$ is the equation for the nonzero product.

The two replacements
$$
                   \theta^2\mapsto\theta^2-F/54,
             \qquad \xi^2\mapsto\xi^2-G/108                      \tag{3}
$$
have integral coefficients in $\mathbb Z[\delta]$. At weight six they give precisely
$$
\begin{aligned}
    \theta^2 &= 540\sigma^3-8\xi^2-\xi\theta-2\xi\omega
             -2\eta^2+\eta\theta+\omega\theta-2\omega^2,\\
    \xi^2 &=36\delta\sigma^3-\xi\eta+\xi\omega .
\end{aligned}                                                     \tag{4}
$$
At equal weight each replacement lowers the ordered pair of exponents of $\theta,\xi$ lexicographically. All other terms have greater weight. Thus reduction terminates at any fixed truncation. We use the second replacement first when both apply.

## 3. Twelve polynomials vanishing at large visits

Take monomials $x^i z^j y^l v^m w^r t^h$ of total degree $D\le21$, excluding multiples of $xz,x^2 y,z^3w,v^3$. Keep the 8,693 satisfying
$$
                        i+2j+l+2m+2r\equiv0\pmod3 .
$$
For each, choose $q\in\{0,1,2\}$ with $q+l+2m+r\equiv0\pmod3$. Multiply the monomial by $\delta^q36^{D-21}$. It is then rational in the original integer variables with a fixed denominator. Indeed both $i+2j+r+2q$ and $l+2m+r+q$ are divisible by three. The normalized germ, after dividing by $t^{21}$, is
$$
          \delta^q\sigma^{21-D} A^{i-j}L^j B^l H^m K^r .          \tag{5}
$$

Expand (5) through weight 43 and reduce by (3). The discarded terms are $O(R^{44})$, using $A\to1$ for a negative exponent. Use the basis $1,\delta,\delta^2$ over $\mathbb Q$. The parts through weight 42 form an integer matrix with 8,693 rows and 9,222 columns. The parts of weight 43 give another 588 columns.

The [exact computation](check_fixed_product.py) gives twelve integer combinations whose first 9,222 entries are zero. Denote their weight-43 parts by $B_i$. Consequently each of the twelve original rational polynomials takes values $O(t^{21}R^{43})=O(R)$ on this end. It vanishes at all sufficiently large integer visits. Dividing by $t^{21}$ and rescaling to
$$
 (\sigma/R^2,\xi/R^3,\eta/R^3,\theta/R^3,\omega/R^3)
$$
shows that the twelve $B_i$ and both differences in (4) are $O(R)$ at these bounded arguments.

## 4. Eliminate the remaining rescaled errors

Continue to use $\sigma,\xi,\eta,\theta,\omega$ for the rescaled arguments. Put $z_0=\xi+\eta-\omega$. The second equation in (4) gives
$$
              \xi z_0=36\delta\sigma^3+O(R),\qquad \sigma=1/36.  \tag{6}
$$
In particular both factors on the left are bounded away from zero.

Every monomial of weight 43 has $\sigma$ exponent $2+3j$ with $0\le j\le6$. In $(36\delta)^6 B_i/\sigma^2$ replace $\omega$ by $\xi+\eta-z_0$ and $\sigma^3$ by $\xi z_0/(36\delta)$. This gives degree-13 forms $P_i$ in $\xi,z_0,\eta,\theta$, still $O(R)$ by (6). The first equation in (4) becomes, up to $O(R)$,
$$
 \theta^2=-12\xi^2-6\xi\eta+(6+15/\delta)\xi z_0
             -4\eta^2+4\eta z_0-2z_0^2+(2\eta-z_0)\theta.        \tag{7}
$$

Here are the remaining two checks in the certificate.

* Every monomial of every $P_i$ is divisible by a generator of
$$
          I=(\xi^5,\xi^3 z_0,\xi^2 z_0^3,\xi z_0^5,z_0^8).
$$
* Multiply the twelve forms by all 49 monomials of degree six with $\theta$ exponent at most one and reduce by (7). The 588 products span **all** 364 degree-19 monomials in $I$ with $\theta$ exponent at most one, over $\mathbb Q(\delta)$.

The support check uses exact coefficients in $\mathbb Z[\delta]$. Reduction preserves membership in $I$. For the spanning check, rank 364 follows already modulo 65519 with $\delta$ mapped to the unique cube root of 18 in that field. Thus the same rank holds in characteristic zero. Evaluating any such linear combination of products at the bounded arguments incurs at most $O(R)$ error. In particular $\xi^9 z_0^{10}=O(R)$, contradicting (6).

The estimates are effective. As in the [zero case](fixed-jets.md#3-the-calculation-and-the-last-height), after constructing the twelve polynomials one can impose the gaps in their values and bound the resulting real semialgebraic set by elimination. This completes the proof. $\square$

## 5. Reproducing the integer check

Run `leancap-run python3 -B check_fixed_product.py` with NumPy, SciPy, Numba, SymPy and python-flint. The matrix construction uses three operations.

1. Reduce pure powers $\xi^i\theta^l$ once. For a given output monomial, the coefficient recurrence in (3) involves coefficients at smaller output weight or, without a shift in $\sigma,\eta,\omega$, at larger input degree $i+l$ or the same input degree and smaller $l$. This is the loop order in `exact_powers`.
2. Use the binomial series of $A^{i-j}L^j H^m$ to combine these powers. Multiplication by $B,K,\sigma$ is then just shifting entries, since no new $\xi$ or $\theta$ powers enter.
3. Find twelve candidate kernel vectors by lifting a modular nullspace. This part uses floating-point arrays for speed. **All** entries of the twelve vectors are then checked by multiplying against the full original matrix over $\mathbb Z$ with FLINT. Only this last check and the exact support and rank checks are needed to certify the result.
