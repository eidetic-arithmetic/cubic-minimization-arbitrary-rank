# Integer cubic minimization with one squared coordinate and any number of free directions

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [The rank-two obstruction](../../../10-Signed-Cubic-Equations/gram/two-guard.md#the-result) · [The one-ray calculation](one-ray.md#one-inequality) · [Finite checks](check_one_square.py)

## The one-square theorem

For a single rational convex quadratic inequality with quadratic part of rank **at most one**, there is an unconditional algorithm minimizing any rational cubic on any full rational lattice coset. It detects emptiness, gives the minimum and an attaining point in the bounded-below case, and otherwise outputs a polynomial path of feasible lattice points on which the objective tends to minus infinity. There is no restriction on the dimension of the lineality space. The equality case on the boundary is decidable for optimization as well.

The two large variables of interest are the signed coordinate $x$ and the height $t\ge s(x)$, where $s$ is quadratic. The other variables are free. The main problem is to control **all** the levels above the lower endpoint without a bound on the condition number of the quadratic form in the free variables. After a rational shear, either one may move vertically down in fixed residue classes, or one may rescale the free vector in proportion to $t$ and round it. In the second case a drop of even one in $t$ gains order $t^2$ in the range of interest. Rounding costs order $t$.

## A quadratic family in one integer parameter

We use a version of parametric closest-vector optimization. Compare [Bogart, Goodrick and Woods, Theorem 1.3](https://arxiv.org/pdf/1909.04762#page=2) for polynomial Euclidean lattices and rational targets. We give the argument for a polynomial **Gram matrix** directly. A squared length can have odd degree. All cutoffs in this algorithm are computable.

**Lemma.** Let $H(j)$ be a symmetric matrix over $\mathbf Q[j]$, $b(j)$ a polynomial column and $c(j)$ a polynomial. For the problem
$$
              \min_{v\in\mathbf Z^m}
                     v^t H(j)v+2 b(j)^t v+c(j),                    \tag{1}
$$
one can determine the answer for all integers $j\ge0$. On each residue class of a computable modulus beyond a computable threshold, either the fibre is unbounded below or the minimum and a minimizer are given by rational polynomials in $j$. In particular minimizing over both $j$ and $v$ is effective.

Check eventual positive semidefiniteness by the signs of the principal minors. A negative direction can always be taken integral for a fixed parameter. All finite exceptions are ordinary rational quadratic problems. For these split the rational kernel by an integral unimodular basis. A nonzero linear term on it gives unboundedness, and otherwise a positive definite ellipsoid search suffices.

### Reduction by leading coefficients

Assume $H$ is positive semidefinite for all sufficiently large $j$. Start with the coordinate basis of $\mathbf Q[j]^m$. We change this basis with constant nonzero determinant over $\mathbf Q$. If a vector $v_i$ has identically zero squared length, it lies in the polynomial kernel by semidefiniteness. Set these vectors aside. For all remaining vectors let $d_i=\deg(v_i^t H v_i)$. Cauchy bounds the degree of the $(i,k)$ entry by $(d_i+d_k)/2$. Divide the rows and columns of the Gram matrix by $j^{d_i/2}$ and take the limit. The resulting matrix is rational positive semidefinite, with zero entries between different parities of the degrees.

If the limit is singular, choose a nonzero rational relation $(a_i)$ in a single parity block, and $k$ of largest degree on its support. Replace $v_k$ by
$$
                    \sum_{a_i\ne0} a_i j^{(d_k-d_i)/2} v_i .
$$
The change of determinant is the constant $a_k$. The coefficient of degree $d_k$ in the new squared length is zero by the relation. Thus the sum of $1+d_i$ over the remaining vectors strictly decreases. The procedure ends with a positive definite limit, possibly of size zero.

Multiply the basis by a common integer to clear all denominators. Its matrix $V(j)$ now has integral polynomial entries and determinant of fixed absolute value $D>0$. By the adjugate identity its lattice contains $D\mathbf Z^m$. It suffices to substitute $v=r+V(j)z$ for all $r\in\{0,\ldots,D-1\}^m$, allowing repetitions. The set-aside coordinates are free with no quadratic terms. A nonzero polynomial linear coefficient there gives unboundedness for every sufficiently large $j$, and identically zero coefficients let us set those coordinates to zero.

### Rounding the longest coordinates first

For each resulting positive definite quadratic part $G$ there are computable $0<c_1<c_2$ such that
$$
       c_1\sum_i j^{d_i}z_i^2\le z^tG(j)z\le c_2\sum_i j^{d_i}z_i^2 \tag{2}
$$
eventually, by the positive definite limit. One can certify the two polynomial matrix inequalities by eventual minor signs. Center the quadratic at its real minimizer $z_*(j)$, a vector of rational functions. Coordinate rounding costs at most $m c_2 j^{d_{\max}}$ above the real minimum. By (2), in every integer optimum any coordinate of maximal degree lies within a fixed distance of its center. Enumerate those bounded offsets from the floor of that center coordinate.

The floor of a rational function is effectively eventually quasi-polynomial. Divide to get a rational polynomial and a remainder tending to zero of known eventual sign. The polynomial has constant fractional part on classes modulo a common denominator. For a zero fractional part a strictly negative remainder costs one, and otherwise the floor stabilizes relative to the polynomial. Substitute each choice on its progression and repeat with the remaining principal submatrix. It still satisfies (2). The recursion produces finitely many polynomial candidates. Eventual comparisons on a common refinement and direct solution at the finite initial parameters finish the proof. The overall minimum follows by univariate optimization. Unboundedness gives either a line in one fixed fibre or a polynomial minimizer on a progression tending in value to minus infinity. $\square$

In particular the same proof handles any cubic on an integral half-space. Split off its primitive normal by a lattice basis. A nonzero pure cubic in the free directions already gives a line of escape, otherwise the problem is (1). A progression can always be further restricted so that a rational polynomial path taking integer values there has integer coefficients in the new index.

## The free quadratic form above a parabola

Substitute the lattice and offset. Rank zero leaves either a half-space or an empty or unrestricted domain. In rank one split off a primitive integral linear form $x$ whose square times a positive rational is the quadratic part. If the linear part on its kernel is zero, enumerate the finitely many possible $x$. Otherwise take a second primitive coordinate there and choose its sign so the inequality reads $t\ge s(x)$ with positive quadratic leading coefficient. Rounding up $s$ amounts to splitting $x$ into finitely many progressions and reparametrizing. Keep the notation $s(x)=\sigma x^2+O(1+|x|)$ with $\sigma>0$ for an integer-valued lower endpoint. For an equality retain only the progressions with no rounding and set $t=s(x)$.

Write the other integral variables as $v$. Again a pure cubic in them gives a line of escape. Otherwise the equality case follows from (1) on each tail of $x$. In the inequality case the quadratic part in $v$ has matrix
$$
                          H(x,t)=tA+B(x)
$$
with $B$ affine. We can assume $A\succeq0$ and $H(x,s(x))\succeq0$ for every integral $x$. Otherwise a fixed feasible fibre admits a negative direction. The tests are univariate, and these conditions suffice for semidefiniteness everywhere on the integer base.

Split $v=(w,u)$ unimodularly with $u$ on $\ker A$. Write $A[w]$ for the positive definite part, allowing the $w$ block to be empty. On the $u$ block $B$ must be constant, say $C\succeq0$, since it is affine and semidefinite for all integral $x$ of both signs. Any kernel of $C$ is a common kernel of $H$ by semidefiniteness. Its linear coefficient either vanishes identically or gives unboundedness on a fixed feasible fibre, because this base is Zariski dense. Discard such a kernel. We now have $C$ positive definite on the remaining $u$ block.

Write the $t^2$ term linear in the free coordinates as $2t^2(d_w^tw+d_u^tu)$. If $d_u\ne0$, fix $x$ and put $w=0$. Taking $u$ near $-t^2 C^{-1}d_u$ has a strictly negative term of degree four in $t$ and only lower corrections. Rounding on a progression is polynomial. Otherwise shift $w$ by $-t A^{-1}d_w$ on its block to kill the remaining $t^2$ linear term. From this point the variable $v$ ranges over translates of $\mathbf Z^m$ depending on residues of $x,t$. We always retain those translates. At this stage the objective is
$$
 f(x,t,v)=a t^3+b(x)t^2+q(x)t+c(x)
          +2(t\ell(x)+r(x))^tv+t A[w]+v^t B(x)v,                \tag{3}
$$
where $b,q,c,\ell,r$ have degrees at most $1,2,3,1,2$, respectively. The constant $a$ is the coefficient **after** the shift. If $a<0$, use fixed $x$ and constant shifted $v$ along a progression in $t$.

## Moving vertically when the cubic coefficient vanishes

Let $a=0$. For a fixed $x$, keeping $w$ bounded and taking $u$ within bounded distance of $-t C^{-1}\ell_u(x)$ gives leading coefficient
$$
                     b(x)-\ell_u(x)^t C^{-1}\ell_u(x)
$$
at $t^2$. Negativity at any integer $x$ gives a polynomial escape on a progression. Otherwise $\ell_u$ is constant and $b$ is constant since the negative of a nonconstant affine square cannot be compensated by an affine function on the whole line. Make this shift of $u$ exactly as a coordinate change. It kills $t\ell_u$ and only changes the affine coefficient of $tw$ and scalar terms, since $B$ is affine. Translate $w$ by an affine function of $x$ to complete its square in the coefficient of $t$. The result, using new letters, is
$$
             b_0 t^2+t\big(A[w]+q_0(x)\big)+C_0(x,w,u),          \tag{4}
$$
where $b_0\ge0$, $\deg q_0\le2$ and $C_0$ has total degree at most three and is at most quadratic in $(w,u)$. Fix a common modulus for the translates.

If $b_0=0$, test whether the slope is negative for any allowed $x,w$. On each residue class of $x,t$ this is just quadratic minimization over the whole translated lattice after substituting the progression for $x$. Every such residue of $t$ is available for every $x$. A negative slope gives a ray on a progression. Otherwise take the least admissible $t$ in that class.

If $b_0>0$, let $q_{02}$ be the coefficient of $x^2$ in $q_0$. If $b_0\sigma+q_{02}<0$, take $t=s(x)$ and bounded shifted coordinates on a progression. The negative quartic top beats $C_0$. Otherwise
$$
                 2b_0s(x)+A[w]+q_0(x)\ge b_0\sigma x^2-O(1+|x|).
$$
Outside a computable finite set this is positive for every $w$, so once again take the least $t$ in its class. This is $s(x)$ plus a bounded periodic offset. Substitution gives (1) on progressions in $x$. At each exceptional $x$ use (1) in $t$ instead. This also covers any finite initial segments created by the normalizations.

## Comparing two heights by rescaling

Suppose $a>0$. First minimize (3) at $t=s(x)$ using (1), taking both tails. Stop if unbounded. Otherwise let $m_0$ be the exact global endpoint minimum. We prove that for all sufficiently large $|x|$ no point with $t>s(x)$ improves this value.

Write $s=s(x)$, so $t>s\gg x^2$ in the range being considered. For given $x,t,w$ we may take $u$ minimizing (3) in its translate. Its distance to the real centre is bounded by a constant, by coordinate rounding with the fixed positive definite matrix $C$. That centre is
$$
            -C^{-1}\left(B_{uw}(x)w+t\ell_u(x)+r_u(x)\right).
$$
Consequently for $V=v/t$,
$$
                  \|V_u\|\ll(1+|x|)(1+\|V_w\|).                    \tag{5}
$$
With no $u$ the same estimate is vacuous. At the same $x$ compare the point to the real point $(s,sV)$. There is an exact identity
$$
 \frac{f(x,t,tV)}{t^2}-\frac{f(x,s,sV)}{s^2}
 = (t-s)\left[
    a+A[V_w]-\frac{q(x)+2r(x)^tV}{st}
                -\frac{(s+t)c(x)}{s^2t^2}\right].                 \tag{6}
$$
The whole affine matrix $B(x)$ and the $t\ell(x)$ term disappear. By (5) the last two terms in the brackets together have magnitude
$$
                            O((1+\|V_w\|)/|x|).
$$
Since $a>0$ and $A$ is positive definite on $w$, the bracket is at least $a/2$ for all large $|x|$, uniformly in the free vector and the higher level.

Round $sV$ to the translate at $(x,s)$ by independently selecting either adjacent coordinate with the probabilities giving that mean. The linear error has zero expectation. The expected quadratic error is at most $\operatorname{tr} H(x,s)/4\le C_1s$. Hence
$$
            f(x,t,v)\ \ge\
            \frac{t^2}{s^2}\left(m_0-C_1s+\tfrac a2 s^2(t-s)\right). \tag{7}
$$
In particular $t-s\ge1$ suffices to make this larger than $m_0$ outside a computable ball. The rounding is only an existence proof. For example one can compute the cutoff in (6) using rational eigenvalue bounds and coefficient sums, and in (7) compare the bracket to $\max(0,m_0)$.

There remain only finitely many $x$, each settled by (1) in $t$. Comparing with $m_0$ and undoing all substitutions proves the theorem. The proof uses no Diophantine approximation estimate and no polyhedral cubic minimization oracle. $\square$
