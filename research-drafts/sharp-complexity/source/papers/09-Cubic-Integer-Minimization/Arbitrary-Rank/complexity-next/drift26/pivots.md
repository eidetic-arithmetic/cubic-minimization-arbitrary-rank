# Which fixed pivots have short remainders?

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The second elimination](layers.md#3-proof-of-theorem-1) · [The shared-variable test](one-row.md#1-two-equivalent-tests)

For $U=2^K$ the next power is $U^K$. At the pivot $U-3$ the least
absolute remainder of $U^K$ has bit length $K-o(K)$. Even a short
common denominator cannot repair the polynomial representation.
There is an exact criterion for every **fixed** polynomial pivot.

## 1. The criterion

Let $D\in\mathbb Z[X]$ be fixed and nonzero. Let $K$ tend to infinity
through positive integers, and put $U=2^K$. A representation consists
of $c\in\mathbb Z_{>0}$ and $P\in\mathbb Z[X]$ satisfying
$$
                       D(U)\mid cU^K-P(U) .                    \tag{1}
$$
Ignore the finitely many $U$ for which $D(U)=0$. Measure its size by
$$
        \max(0,\deg P)+\log(2+c)+\log(2+\|P\|_1)
$$
with degree contribution zero for the zero polynomial. The norm sums
the absolute coefficients.

**Theorem 1.** The following are equivalent.

* Along some sequence $K\to\infty$ there are representations of size
  $o(K)$.
* Every nonzero complex root of $D$ is $2^j\zeta$ for some
  $j\in\mathbb Z$ and root of unity $\zeta$.
* For all sufficiently large $K$ there are representations of bounded
  degree with $c$ bounded and coefficient bit lengths $O_D(\log K)$.
  They are computable in polynomial time in $\log K$ for fixed $D$.

Thus if the root condition fails, every representation has size
$\Omega_D(K)$. A monic pivot allows only $j\ge0$. Examples passing
the test include $X-2$, $2X-1$ and $(X^2+4)^3$. The pivot $X^p-2$
fails for each fixed $p>1$. In particular a product such as
[the one-row coefficient](one-row.md#1-two-equivalent-tests)
containing $X^{Lp}-2^L$ for a fixed $p>1$ fails already at the
fixed divisor $X^p-2$.

**Uniform upper bound.** When $D$ varies, the positive case is
recognizable and the construction runs in polynomial time in the
explicit dense length of $D$ and the bit length of $K$. Thus the
positive case applies to polynomially growing determinants in
[the second elimination](layers.md#3-proof-of-theorem-1).

**Why a common denominator suffices.** To impose
$D(U)\mid A(x)+U^K B(x)$, read the ordinary short integer
$$
                   t=\frac{cU^K-P(U)}{D(U)}\bmod c .
$$
This uses exact division by indexed arithmetic. The test is exactly
$$
     cD(U)\mid cA(x)+(P(U)+tD(U))B(x).                          \tag{2}
$$
Indeed the right-hand expression is congruent to
$c(A(x)+U^K B(x))$ modulo $cD(U)$. All new polynomial coefficients
are short whenever the data in (1) are short. The small-quotient
argument in [the interval proof](../space/intervals.md#divisibility-and-the-ordinary-order)
applies unchanged. One can guess $c,P$ and verify (1) on a branch.

In the application $K=2^n$ the positive case has descriptions of
polynomial size in $n$. The negative case rules out such a description
even on an infinite subsequence of these $K$. The lower bound is
asymptotic for a fixed pivot. It puts no restriction on a different
elimination or on algorithms using other arithmetic.

## 2. Constructing the remainders

Factor $D$ into its integer content and powers of distinct primitive
irreducible polynomials. Consider a factor $f^e$ with nonzero root
$2^j\zeta$, where $\zeta^r=1$. Write $K=rh+t$ with $0\le t<r$.
For $j\ge0$, $f$ divides $X^r-2^{jr}$ over the integers, by
primitivity. Expand $U^K=U^t(2^{jr}+(U^r-2^{jr}))^h$. Modulo
$f(U)^e$ only the terms with $i<e$ survive, giving the expression
$$
           U^{t+j}\sum_{i=0}^{e-1}\binom hi
                     2^{-j(t+ri)}(U^r-2^{jr})^i .              \tag{3}
$$
Here $2^{jr(h-i)}=U^j2^{-j(t+ri)}$ for the retained indices.
A constant power of two clears the denominators, as required in (1).

For $j=-s<0$ put $W=2^s U$. Now $f$ divides $(2^sX)^r-1$
and $f(0)=\pm1$. Expand
$$
               U^s U^K=W^K\equiv
                   W^t\sum_{i=0}^{e-1}\binom hi(W^r-1)^i
                                      \pmod {f(U)^e}.
$$
Modulo $f(X)^e$ the inverse of $X$ is an integer polynomial, since
the constant term of $f(X)^e$ is a unit. Multiply by its $s$th power.
For the zero root the residue modulo $U^e$ is zero for $K\ge e$.

To combine the powers $F_i=f_i^{e_i}$, put
$G_i=\prod_{j\ne i}F_j$. Use a common fixed denominator $c_0$ so
$F_i(U)\mid c_0U^K-P_i(U)$ for every $i$. Find integer polynomials
$B_i$, $\deg B_i<\deg F_i$, and a positive integer $R$ with
$$
                        \sum_i B_iG_i=R.
$$
Indeed the map from these polynomial slots to polynomials of degree
less than $\sum_i\deg F_i$ is square and injective, by reducing
modulo each $F_i$. Use its adjugate with the sign of the determinant.
Consequently $Rc_0 U^K-\sum_i B_i(U)G_i(U)P_i(U)$ is divisible by
the **product** of the $F_i(U)$, even if they share integer factors.
Multiply by the absolute integer content of $D$. For constant $D$
take $c=|D|$, $P=0$. This proves the constructive implication,
since the binomial coefficients in (3) have $O_D(\log K)$ bits.

For uniformity let $d=\deg D\ge1$ and let $b$ bound its coefficient
bit lengths. The ordinary root bounds for $D$ and its reciprocal
after removing zero roots give $|j|\le b+1$. For a root of unity of
exact order $r$ we have $\varphi(r)\le d$ since multiplication by
$2^j$ preserves the field degree. The elementary prime-power product
gives $\varphi(r)^2\ge r/2$ (only the factor $2^1$ can lose).
Enumerate these $j,r$, form primitive associates of
$\Phi_r(2^{-j}X)$ and divide them out, including all multiplicities.
The remaining polynomial after removing zero roots must be constant.
Here $\Phi_r$ is the cyclotomic polynomial, computable by division
from $X^r-1$ and the smaller orders. Candidate coefficients have
polynomial bit bounds by expansion in the roots, and exact factors
of $D$ do too by the same bounds and divisibility of leading
coefficients. All exponents in (3) other than $h$ are polynomially
bounded in $b,d$. Each required binomial has $O(d(1+\log K))$ bits.
For $K<d$ simply use $P=X^K$, $c=1$. The adjugate calculation is
ordinary polynomial-time integer linear algebra with polynomial
bit bounds by determinant expansion. This proves the uniform claim.

## 3. An approximation by finitely many powers

We use the classical number-field Subspace Theorem in the
[$S$-integral product form](../../cubic-flags/sieve-schmidt.tex#L130-L159).
Normalize absolute values for the product formula. In a fixed number
field take a finite set $\mathcal S$ of places including the infinite
places. For each $v\in\mathcal S$ fix a full independent system of
linear forms $L_{iv}$. Nonzero $\mathcal S$-integral vectors $x$
of dimension at least two satisfying
$$
                   \prod_{v\in\mathcal S}\prod_i|L_{iv}(x)|_v
                        < H(x)^{-\epsilon}
$$
lie in finitely many proper linear subspaces, for every fixed
$\epsilon>0$. Here $H$ is projective multiplicative height.
Write $h$ for absolute logarithmic height of a number. In particular
$h(\gamma^K)=K h(\gamma)$, and for a nonzero number height zero
is equivalent to being a root of unity.

Assume (1) on a sequence with representation size $o(K)$. Fix a
nonzero root $\alpha$ of $D$ and work in $\mathbb Q(\alpha)$.
Choose $\mathcal S$ so that $2,\alpha$ are $\mathcal S$-units.
Put
$$
       u=c\alpha^K,\qquad v=P(\alpha),\qquad
       q=\frac{u-v}{U-\alpha} .
$$
We have $h(c),h(v)=o(K)$ by polynomial evaluation at the fixed
number $\alpha$, and $h(q)=O(K)$. Also $q$ is $\mathcal S$-integral.
Indeed $cU^K-P(U)=lD(U)$ for an integer $l$. The polynomial
$cX^K-P(X)-lD(X)$ vanishes at $U$, so division by $X-U$ is exact
over $\mathbb Z[X]$. Its quotient at $\alpha$ is $-q$.
This step allows arbitrary leading coefficients of $D$.

If $q=0$ infinitely often, $K h(\alpha)\le h(v)+h(c)=o(K)$
there and the conclusion follows. Otherwise pass to a subsequence
with $q\ne0$, and either with $v$ always zero or with $v$ never zero.
For a fixed integer $t\ge1$ use the vector
$$
                q,\quad u U^{-i},\quad v U^{-i}
                            \quad(1\le i\le t),                  \tag{4}
$$
omitting the last group if $v=0$. Its coordinates are
$\mathcal S$-integers and its log height is $O_t(K)$.
At the infinite places replace the first coordinate by
$$
       q-\sum_{i=1}^{t}\alpha^{i-1}(u-v)U^{-i}
                           =q(\alpha/U)^t .
$$
Keep the other coordinates and all finite-place forms unchanged.
The product of the absolute values of the first forms is at most
$$
           \exp\big(h(q)+t h(\alpha)-t K\log 2\big).
$$
For each other coordinate its product over $\mathcal S$ is at most
$\exp(o(K))$, because the powers of $2$ and $\alpha$ cancel and
the remaining factor is $c$ or $v$. Choose $t$ so large that
the first bound decays exponentially. The Subspace Theorem gives
a nonzero fixed linear relation on an infinite subsequence,
$$
                 d q+u A(U^{-1})+v B(U^{-1})=0 ,
$$
where $A,B$ are fixed polynomials and $B$ is omitted for $v=0$.

Writing $Z=U^{-1}$ and multiplying by $1-\alpha Z$ gives
$$
          u F(Z)+v G(Z)=0,\qquad
          F=dZ+(1-\alpha Z)A,\quad
          G=-dZ+(1-\alpha Z)B .                                \tag{5}
$$
When $v=0$ this forces $F$ to vanish identically. At $Z=1/\alpha$
we get $d=0$, then $A=0$, impossible. In the other case both $F,G$
are nonzero polynomials, since vanishing of one forces vanishing of
the other and then the original relation is zero.

## 4. Why the exponent must be integral

Write $F(Z)=Z^f F_0(Z)$ and $G(Z)=Z^g G_0(Z)$ with nonzero
constant terms remaining. At one fixed infinite place (5) gives
$$
       \gamma^K=b_K(1+O(2^{-K})),\qquad
       \gamma=\alpha\,2^{g-f},\qquad
       b_K=-\frac{vG_0(0)}{cF_0(0)} .                           \tag{6}
$$
Use the ordinary modulus at the chosen embedding for the error.
We have $h(b_K)=o(K)$, and $b_K$ need not be $\mathcal S$-integral.
Apply the same theorem to the $\mathcal S$-integral pair
$$
           (cF_0(0)\gamma^K,\ -vG_0(0)),
$$
enlarging $\mathcal S$ for the fixed coefficients. Its log height
is $O(K)$. Keep the coordinate forms except at the chosen place,
where the first is replaced by the difference. The product for
the unmodified coordinates is at most $\exp(o(K))$ by the product
formula on $\gamma$. The replacement saves $\exp(-\eta K)$ for
some $\eta>0$ by (6), including the local normalization. Thus the
ratio of the two coordinates is constant on an infinite subsequence.
It tends to one, so $\gamma^K=b_K$ there. This forces
$K h(\gamma)=o(K)$, hence $\gamma$ is a root of unity.
The identity $\alpha=2^{f-g}\gamma$ proves the necessity and
completes Theorem 1. $\square$

## 5. The particular pivot at three

**Corollary 2.** If $r_K$ is a signed least absolute remainder of
$3^K$ modulo $2^K-3$, then $|r_K|=2^{K-o(K)}$.

**Proof.** Suppose $|r_K|\le 2^{(1-\epsilon)K}$ on an infinite
subsequence for a fixed $\epsilon>0$. The integer
$q_K=(3^K-r_K)/(2^K-3)$ satisfies
$$
            |q_K-(3/2)^K|
                   \le C\big((3/4)^K+2^{-\epsilon K}\big) .
$$
Use the pair $(q_K,(3/2)^K)$ over $\mathbb Q$ with places
$\infty,2,3$. Replace the first coordinate by the difference at
infinity only. The product is bounded by the displayed error since
$q_K$ is integral and the second coordinate is a unit away from
$2,3$. The log height is $O(K)$, so some fixed ratio occurs
infinitely often. It must be one by the approximation. This is
impossible since $(3/2)^K$ is not integral. The elementary upper
bound $|r_K|\le(2^K-3)/2$ for large $K$ finishes the proof. $\square$

Since $U^K\equiv3^K\bmod(U-3)$, this answers the representation
question in [the boundary example](layers.md#4-dense-systems-with-a-growing-remainder).
Corollary 2 gives the size of the ordinary residue, and Theorem 1
excludes all short representations (1). Neither is a lower bound
on the space of an algorithm for the congruence.

Run `leancap-run python3 -B check_one_row.py` here with SymPy.
[The checker](check_one_row.py) tests 336 cleared congruences on a
polynomial with repeated roots, zero roots, nontrivial content and
both signs of $j$. It also checks [the shared-variable reduction](one-row.md)
on 655,360 quotient trials, 292 binary addresses and six simultaneous
products with all 728 nonzero combinations of errors $0,\pm1$.
The asymptotic obstruction in §§3–5 uses the Subspace Theorem.
