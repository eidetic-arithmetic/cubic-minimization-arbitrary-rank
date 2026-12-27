# Seven degree-nineteen polynomials on the zero branch

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Mixed edge](fixed-mixed.md#keep-the-mixed-edge) · [Converse](fixed-converse.md) · [Exact certificate](check_fixed_jets.py)

## 1. Exclusion at both edges

Write $a^3=2,b^3=3$ with positive roots. In the integer variables $n,X,Z,Y,V,W$ put
$$
 t=n-1/2,\quad x=X/a,\quad z=Z/a^2,\quad y=Y/b,\quad v=V/b^2,\quad w=W/(ab).
$$
The objective is
$$
 f=N(n-1,x,z)+N(z,w,v)+N(v,y,n)-3n/4,\qquad N(r,s,t)=r^3+s^3+t^3-3rst .
$$

**Theorem.** On the nonnegative integer orthant with $f\le 1/4$, there is an effective upper bound for $n$ whenever
$$
                  xy=tw\quad\text{and}\quad (xz-t(n-1))(yv-tn)=0 .       \tag{1}
$$
In particular $XY=(n-1/2)W$ alone gives an effective upper bound at $f=1/4$, or if $3\mid36f$, or if $f\le -1/12$. These last implications use the [converse theorem](fixed-converse.md).

The proof cuts the real end of the extra equations by rational polynomials tending to zero. The [obstruction on the full level](../general/triangle.md#1-what-persists-at-rank-six) does not apply to this smaller set. The argument on (1) uses only polynomial identities, linear algebra and real estimates.

## 2. Local coordinates and the rational test space

At any large visit write
$$
 (x,z,y,v,w)=t\mathbf1+(-1/3,-1/6,1/3,1/6,0)+O(t^{-1/2}).
$$
By the [sublevel expansion](fixed-mixed.md#keep-the-mixed-edge), $36f$ is an integer in $[-13,9]$ at large $n$. Indeed $f\ge -3/8-O(t^{-1/2})$ there. Work first with $xz=t(n-1)$. For the second edge make the substitution
$$
 (n,x,z,y,v,w)\longmapsto (1-n,-y,-v,-x,-z,-w) .
$$
It exchanges the two edge equations, preserves $xy=tw$, replaces $t$ by $-t$ and $f$ by $-3/4-f$. The new variables have the same displayed expansion with $|t|^{-1/2}$ as error. The two cube roots trade places. Thus throughout the proof we use $xz=t(n-1)$, allow either sign of $t$ and take
$$
                   f=\lambda=k/36,\qquad -36\le k\le9 .
$$

Set $s=1/t$ and introduce
$$
 A=x/t=1-s/3+\xi,\qquad B=y/t=1+s/3+\eta,\qquad H=v/t=1+s/6+\theta .
$$
Write $L=1-s/2$. The rank-one equations give $z/t=L/A$ and $w/t=AB$. They are the two minors with pivot $t$ in the matrix with rows $(x,n-1,w)$ and $(t,z,y)$. Multiplication of $(f-\lambda)/t^3$ by $A^3$ gives
$$
 F=\big(-1+3s-cs^3+A^3+(1+A^3)B^3+2H^3-6BH\big)A^3+2L^3,
 \qquad c=\lambda+3/8\ne0 .                                      \tag{2}
$$
Give $(s,\xi,\eta,\theta)$ weights $(2,3,3,3)$. Their sizes are bounded by the corresponding powers of $|t|^{-1/2}$. The lowest part of $F$ is
$$
             F_6=6(3\xi^2+3\xi\eta/2+\eta^2+\theta^2-\eta\theta)-cs^3 .
$$

Use all monomials
$$
                  x^i z^j y^l v^m w^r t^h
$$
of total degree at most 19 with
$$
           ij=il=jr=0,\qquad m\le2,\qquad
           i+2j+r\equiv l+2m+r\equiv0\pmod 3 .
$$
The congruences make every monomial rational in the original integer coordinates with fixed denominators, even after the reflection. The product restrictions remove multiples of $xz,xy,zw$, using the three minors. No independence claim about this list is needed.

Divide each monomial by $t^{19}$. Its exact germ is
$$
          s^{19-i-j-l-m-r-h} A^{i-j+r} L^j B^{l+r} H^m .          \tag{3}
$$
Expand through weight 39 and eliminate $\theta^2$ by replacing it with $\theta^2-F/6$. On the right every term has greater weight than six or has the same weight and lower $\theta$ degree. This gives a terminating reduction after truncation. Along the real branch every discarded term is $O(|t|^{-20})$. For a negative exponent in (3) this follows also by the finite Taylor formula near $A=1$.

## 3. The calculation and the last height

The [certificate](check_fixed_jets.py) gives the following finite linear algebra for each of the 46 values of $k$.

* The 1,223 columns (3), projected onto the 1,274 reduced monomials of weights through 38, have rank 1,216. Choose a rational basis of the kernel. Write $G_1,\ldots,G_7$ for the remaining parts of weight 39 of these seven combinations.
* In $\mathbb Q[s,\xi,\eta,\theta]/(F_6)$ with $\theta$ exponent reduced to zero or one, every $G_i$ is supported on monomials divisible by at least one of
$$
                         \xi^7,\qquad s^3\xi^3,\qquad s^6 .         \tag{4}
$$
* Multiply each $G_i$ by each of the 45 reduced monomials of weight 24 and reduce modulo $F_6$. These 315 products span **all** 233 reduced monomials of weight 63 satisfying (4).

To reproduce the ranks, take pivot row and column lists modulo 100003 after clearing each of the first 1,274 rows. Solve for the seven free columns on that square submatrix over the rationals and check the result on every row over the rationals. Compute the weight-39 parts on the original unscaled rows. Test (4) exactly. The products stay in the displayed support because reduction of $\theta^2$ preserves divisibility by each generator. All their coefficients reduce modulo the same prime, and rank 233 there suffices for the final spanning assertion. The checker uses SymPy and python-flint. Run `leancap-run python3 -B check_fixed_jets.py 9` for the positive end at $1/4$ or omit the argument for both ends of the full sublevel.

Each kernel vector gives a rational polynomial on the original grid with a fixed common denominator. Its value is
$$
                     t^{19}\big(G_i+O(|t|^{-20})\big)
                          =O(|t|^{-1/2}).
$$
Therefore all seven polynomials vanish at sufficiently large integer visits. Put $R=|t|^{-1/2}$ and rescale the variables to $(s/R^2,\xi/R^3,\eta/R^3,\theta/R^3)$. At these bounded arguments $F_6$ and all seven $G_i$ are $O(R)$. The last spanning assertion applies in particular to
$$
                       s^{30}\xi,\qquad s^{30}\eta,\qquad s^{30}\theta .
$$
The first rescaled variable is $\pm1$. Hence the other three rescaled variables are $O(R)$, contradicting $F_6=O(R)$ since $c\ne0$.

All thresholds are effective. For instance after constructing the polynomials, take the sublevel with the additional exact equations and impose that each polynomial is zero or has absolute value at least the reciprocal of its cleared denominator. The argument proves boundedness of $n$ on this real semialgebraic set after also imposing the finite list of levels. Real elimination computes an upper bound. $\square$
