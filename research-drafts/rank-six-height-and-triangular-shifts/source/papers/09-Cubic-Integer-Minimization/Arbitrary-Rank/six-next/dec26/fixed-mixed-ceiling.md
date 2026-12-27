# Exactly twelve points on the mixed determinant

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [The six nonzero cases](fixed-mixed-levels.md) · [The zero cases](fixed-jets.md) · [Search through a million digits](fixed-height.md)

## The count

On the nonnegative integer orthant of the shifted triangle at $a^3=2,b^3=3$
there are exactly **twelve** points with
$$
                f\le 1/4,\qquad XY=(n-1/2)W.
$$
Ten have $n=0$. The other two have $(n,X,Z,Y,V,W)$ equal to
$(1,0,0,0,0,0)$ and $(1,0,0,1,1,0)$.

We prove a numerical version of the [mixed determinant theorem](fixed-mixed-levels.md#the-six-nonzero-cases).
Set $M=10^{1\,000\,000}$. Through $M$ the two points of positive height follow
from the [finite list](fixed-height.md#exact-points-through-a-million-decimal-places-in-the-height).
At $n=0$ we need $W=XY=0$ and
$$
             18(X^3+Z^3)+12Y^3+8V^3+54XZ\le45.
$$
All four entries are zero or one. With $X=0$ all eight choices work.
With $X=1$ we need $Z=Y=0$, giving two more.

## The cases above the search

Suppose $n>M$, $t=n-1/2$ and $R=t^{-1/2}<10^{-499999}$.
Use the [transverse expansion](fixed-mixed.md#keep-the-mixed-edge)
with errors $R(r,s,d,e,w)$ instead of the factor $1/\sqrt n$.
Each of the five rescaled errors has absolute value at most three
by the [width bound](fixed-height.md#an-explicit-width). Write
$k=36f$, $c=D_aD_b/t$ as in the mixed determinant theorem.
We record margins so that no unspecified initial interval is needed.
$$
\begin{aligned}
 |f+3/8-q(r,s,d,e,w)| &\le 10^5 R,\\
 |w-r-d| &\le 100R,\\
 |c-6(r+s)(d+e)| &\le 10^5 R.
\end{aligned}
$$
For the first line each normalized triple has entries
$t+u_i+Rr_i$ with consecutive offsets from $-1/2$ to $1/2$ in
steps of $1/6$. In its norm replace the sum of entries by $3t$
plus the sum of offsets plus $R\sum r_i$, and expand half the sum
of squared differences. The terms multiplied by $3t$ give
$3t/4+q$ in total, since the offset cross terms telescope.
The three offset sums $-1,0,1$ multiply the same constant and cancel.
All other terms are bounded by $10^5R$ using $|r_i|\le3$ and $R<1$.
The second line follows by expanding $\bar X\bar Y=t\bar W$.
For the third, the differences between $D_a,D_b$ and
$2(r+s)/R,3(d+e)/R$ respectively are at most 100 by expansion.

Thus $-13\le k\le9$. Replacing $w$ by $r+d$ changes $q$ by less than
$10^5 R$ by the displayed quadratic in the transverse expansion.
The [two relative eigenvalue bounds](fixed-converse.md) therefore give
$$
 -2(k/36+3/8)-10^7R \le c\le (10/3)(k/36+3/8)+10^7R.
$$
In the [six-case reduction](fixed-mixed-levels.md#the-six-nonzero-cases)
all strict comparisons have margin greater than $1/1000$. Consequently
we have those six cases or the zero product. On the zero product use
the [reflection](fixed-jets.md#2-local-coordinates-and-the-rational-test-space)
if necessary, replacing $t$ by $-t$ and $k$ by $-27-k$.
The range $-36\le k\le9$ covers both signs, and $R=|t|^{-1/2}$.

## Numerical sizes of the two certificates

Use the [degree-21 coordinates](fixed-mixed-levels.md#a-pair-of-square-replacements)
unchanged. For the [degree-19 coordinates](fixed-jets.md#2-local-coordinates-and-the-rational-test-space)
put $s=36\sigma$, $\xi=6x$, $\eta=6y$, $\theta=3z$ in equation (2)
there. Use the equation divided by 54 to replace $z^2$.
Its part of weight six is
$$
  12x^2+6xy+4y^2+z^2-2yz-864(k/36+3/8)\sigma^3 .
$$
Multiply each degree-19 reading of total degree $D$ by $36^{D-19}$.
After division by $t^{19}$ also multiply the local expression by the
common unit $A^{19}$, where $A=1-12\sigma+6x$. Formula (3) there
then becomes a polynomial, since the exponent of $A$ is now
$19+i-j+r$. This is the normalization in the
[zero-product check](check_fixed_mixed_ceiling.py).
At the actual visit $1/2<|A|<2$.

The [zero-product](check_fixed_mixed_ceiling.py) and [nonzero-product](check_fixed_mixed_levels.py) checks give the following
facts with the indicated scalings.

* In both cases all the polynomial combinations have integral multipliers
  below $2^{300}$ in absolute value. They kill all reduced coefficients
  through weight $2d$ for $d=19,21$ respectively. The reduced terms of
  weight $2d+1$ have coefficients below $2^{300}$ too.
* In degree 19 the seven leading forms have the
  [specified support](fixed-jets.md#3-the-calculation-and-the-last-height).
  Their weight-24 products after reduction by the initial equation have
  rank at least 233 and integer coefficients below $2^{320}$.
  In degree 21 the eleven forms obey the [two restrictions](fixed-mixed-levels.md#two-coefficient-restrictions-give-the-whole-span)
  with product rank at least 337.

Here are explicit bounds for the truncations. Each starting monomial after
normalization has coefficient sum below $10^{200}$ in absolute values.
Indeed it is a product of fewer than 100 linear factors each of coefficient
sum below 100, counting $\mathsf W$ as two factors and including $A^{19}$
where used. Each replacement rule has coefficient sum below $10^{30}$
by the displayed local equations. For example in degree 19 the largest
product uses at most nine factors with coefficient sum at most 19, and
in degree 21 the factors have coefficient sum below 100 and there are
at most six per product. The degree in the variables whose squares are
replaced is at most three in every rule. Thus twice the weight minus
the total degree in these variables strictly increases on each branch.
Until the cutoff this quantity is at most 86, so at most 87 substitutions
occur on any branch. Including fewer than 3,000 starting monomials with
the multiplier bound above, the sum of absolute coefficients including
the first discarded terms is below $10^{3000}$.

All rescaled variables have size at most four, with $|\sigma|=1/36$ or
$1/72$ after rescaling. The discarded monomials have ordinary degree
below 150 by the same factor counts and the cutoff. Therefore the normalized
combinations have size at most $10^{4000}R^{2d+1}$. In the original
coordinates they have size at most $10^{4010}R$, also allowing division
by $A^{19}$. Their common grid denominator divides
$72^{21} 6^{42}2^{21}$ by the character congruences, so all vanish.
After rescaling, each leading form is consequently of size at most
$10^{4000}R$, and the initial equations of weight six hold with error
at most $10^{100}R$ by direct expansion.

## From the rank tests to the numerical contradiction

In degree 19 the 315 reduced products thus have size at most
$10^{5000}R$. Indeed the multiplier has degree at most twelve and
the single reduction of $z^2$ uses the initial equation with the
error above. The monomials $\sigma^{30}x,\sigma^{30}y,\sigma^{30}z$
are among the 233 target monomials. Select an invertible 233-row
minor. Its determinant has absolute value at least one, and its cofactors
are bounded by $233!\,(2^{320})^{233}<10^{25000}$.
All three variables have size below $10^{31000}R$, contradicting
the initial equation since $|864(k/36+3/8)\sigma^3|>10^{-4}$.

In degree 21 use (1) in the [eleven-form argument](fixed-mixed-levels.md#eleven-equations-at-the-limiting-point).
At the rescaled arguments $|A|,|B|\le24$, and
$|AB-1728c\sigma^3|\le10^{100}R$, giving $|AB|>10^{-3}$.
The quadric there holds with error below $10^{110}R$.
The 396 products, now in normal form, have size below $10^{6000}R$
and become integral polynomials with coefficients below $10^{400}$
after multiplication by $10368^{20}$.

For those last estimates, the eleven forms use at most 196 terms
of size in coefficients below $2^{300}$. Divide by $\sigma^2$,
replace $(\sigma^3)^j$ for $0\le j\le6$ by $(AB/(1728c))^j$
and substitute the two linear expressions for $p,q$. Clear by
$4(1728c)^6$ as there. Before reduction, even after multiplication by
a monomial of degree five, the coefficient sum is below $10^{120}$.
The error from these substitutions is below $10^{4500}R$, by the
difference of powers with all arguments bounded by 24.
On replacing $x^2$ its right side has denominator dividing $10368$
and coefficient sum below five. At most 18 replacements occur per branch
since the $x$-degree drops. They cost at most
$18\cdot 10^{120}5^{18}24^{18}10^{110}R$ in further error.
The stated estimates follow, even counting the clearing factor for size.

Select 337 independent cleared products and 337 columns with nonzero
minor. Since $(AB)^9$ is in the row span over $\mathbb Q$, its coordinates
in the selected rows are bounded by $337!\,10^{400\cdot337}<10^{136000}$
by Cramer's rule on those columns. Hence
$|(AB)^9|<10^{143000}R$, impossible. This proves the count.

Run `leancap-run python3 -B check_fixed_mixed_ceiling.py` for all 46
zero-product levels and `leancap-run python3 -B check_fixed_mixed_levels.py`
for the six nonzero cases. Both use the dependencies of the
[first cross product calculation](fixed-product.md#5-reproducing-the-integer-check).
