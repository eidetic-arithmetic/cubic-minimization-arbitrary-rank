# Integer minimization of cubics on one fixed convex paraboloid

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [Homogeneous level version](rectangular.md#keeping-all-intermediate-results-in-the-radical) · [The polyhedral problem](../../09-Cubic-Integer-Minimization/Arbitrary-Rank/README.md) · [Checks](check_paraboloid.py)

## The two verdicts

Fix a computably enumerable set $A\subseteq\mathbf N$. There is a fixed dimension $N$ and a single closed convex feasible set
$$
                  \mathcal P=\{(x,t,w,Z):t\ge x_1^2+\dots+x_9^2\}
                                 \subset\mathbf R^N
$$
with all other coordinates free. The following problems on its integer points encode membership in $A$. In each one the objective is an integral cubic with a **fixed homogeneous cubic part**. The coefficients of lower degree are computable polynomials in the input $n$.

1. The cubic is nonnegative throughout the real feasible set and its integer minimum is zero if $n\in A$ and one otherwise. In the latter case the origin is the unique integer minimizer. All dependence on $n$ can be confined to one added square of a linear form.
2. If $n\notin A$ the cubic is coercive on the feasible integer points, with unique minimum zero at the origin. If $n\in A$ it is unbounded below along an integral affine ray. Both the real feasible set and the degree-three part are unchanged as the input varies.

For complete $A$, zero attainment in the first promise problem and unboundedness in the second are c.e.-complete. In particular even deciding whether the origin is a minimizer can fail. The hypothesis that the feasible set be a rational polyhedron in [the cubic optimizer](../../09-Cubic-Integer-Minimization/Arbitrary-Rank/README.md#cubic-integer-minimization-in-arbitrary-rank) matters. Here just one convex quadratic inequality is present. The number nine is the rank of its quadratic part. It says nothing about the number of free variables or the difficulty of the remaining *polyhedral* cases.

Let $m=9$, $s=x^t x$ and use the fixed signed polynomial $P(n,x)=\sum_\nu c_\nu(n)x^\nu$ in [Sun's nine-variable theorem](rectangular.md#keeping-all-intermediate-results-in-the-radical). The construction below applies in any positive number $m$ of signed unknowns. Use the rectangular table $Z$ with one column per slot of $w$. For any list $L$ of linear forms define
$$
   R_L=t\|w\|^2-2x^tZw+\|Z\|_F^2+\|L\|^2
         =(t-s)\|w\|^2+\|Z-xw^t\|_F^2+\|L\|^2.                    \tag{1}
$$
Extra slots needed to match dimensions in the two examples can always be constrained to zero by including them in $L$.

## The nonnegative cubic

Take all [the monomial, copy, trace and output reports](rectangular.md#a-rectangular-table) with $X=x$, omitting the scale equation $w_0=y$. The constant monomial slot is $w_0$. Use
$$
                           (w_0-1)^2+2R_L .                       \tag{2}
$$
At an integral zero all reports hold and $w_0=1$, so the table evaluates $P$ correctly and $P(n,x)=0$. Each such root gives a unique zero, with $t=s$. The origin has cost one. In fact every integral point of cost at most one has $R_L=0$ by integrality. For $w_0\ne0$ the monomial recursion gives $w_\nu=w_0 x^\nu$ and the last report implies $P(n,x)=0$. For $w_0=0$ every monomial and every table entry is zero. The copy and trace reports then give $x=t=0$. This proves part 1.

## Preventing a nearly correct calculation from escaping

A change from $(w_0-1)^2$ to $-w_0^2$ in (2) is unsafe. A small error early in a product chain can be multiplied by arbitrarily large powers of $x$ on its way to the final report. Instead start the computation at a multiple of the coordinate that earns the negative square. Construct this multiple using the same table. Errors in this preliminary operation have to be small **after dividing by the multiple**, uniformly in both the coefficients and $x$.

Fix $D\ge1$ bounding the degree in $x$. Put
$$
      B=2+\sum_\nu c_\nu(n)^2,\qquad a=B+s,\qquad K=2D+2m+3 .
$$
Thus $B\ge1+\sum_\nu|c_\nu(n)|$ and $a\ge1+\sqrt s$. Use slots $g_0=k,g_1,\ldots,g_D=w_0$ and $h_{ji}$ for $0\le j<D,1\le i\le m$. The reports in $L$ now consist of
$$
 h_{ji}-Z_{i,g_j},\qquad g_{j+1}-B g_j-\sum_i Z_{i,h_{ji}},
 \qquad w_\nu-Z_{i,w_{\nu-e_i}}\ (\nu\ne0),
 \qquad \sum_\nu c_\nu(n)w_\nu .                                \tag{3}
$$
Use one chosen predecessor for each nonconstant monomial in a downward closed set, including all needed terms. Here $g_D,w_0$ are the same slot. Drop the copy and trace reports of (2). The list is linear in the passive coordinates $w,Z$, with no constant or dependence on $x,t$. At exact table evaluations the first two reports multiply $g_j$ by $a$.

**Uniform estimate.** At each integer $x$ with $P(n,x)\ne0$ and all real $t\ge s,w,Z$ one has
$$
                               |k|\le K\sqrt{R_L}.                  \tag{4}
$$
Write $U=\sqrt{R_L}$. Each report and each error $Z_{i,j}-x_iw_j$ is bounded by $U$ by (1). Thus $|h_{ji}-x_i g_j|\le2U$ and
$$
 |g_{j+1}-a g_j|
     \le (1+m+2\textstyle\sum_i |x_i|)U
     \le (1+2m+s)U\le(m+1)aU.
$$
Divide by $a^{j+1}$ and telescope, using $a\ge2$, to get
$$
                       |w_0/a^D-k|\le 2(m+1)U .
$$
In the monomial recursion each step has error at most $2U$. Hence
$$
       |w_\nu-x^\nu w_0|\le2D(1+\sqrt s)^{D-1} U .
$$
The final report now gives
$$
 |P(n,x)w_0|\le\left(1+2D a^{D-1}\sum_\nu |c_\nu(n)|\right) U
                     \le (1+2D)a^D U .
$$
Since $|P(n,x)|\ge1$, the two bounds prove (4). The only arithmetic input here is the unit gap in a nonzero integer value of $P$.

## An integral ray or a coercive restriction

Use the cubic
$$
                  J=t^2+s+(K^2+1)R_L-k^2.                         \tag{5}
$$
If $n\in A$, choose an integral root $x$ and $t=s$. Starting with $k=1$ compute every slot exactly and put $Z=xw^t$. All reports vanish. Holding $(x,t)$ fixed and multiplying $(w,Z)$ by a positive integer $q$ gives $J=t^2+s-q^2$, an integral ray.

Otherwise (4) gives $J\ge t^2+s+R_L$ throughout the feasible set with integer $x$. In a fixed sublevel this bounds $t,x$, giving just finitely many integer $x$. At each such $x$, ignore the nonnegative term $(t-s)\|w\|^2$ in (1). The remaining quadratic form in $(w,Z)$ is positive definite. Indeed zero would force $Z=xw^t$, then $k=0$ by (4) at $t=s$, then all the slots to vanish by (3) in order. Thus the sublevel is bounded, even with $t,w,Z$ real. In particular the origin is the unique minimizer. This proves part 2.

The negative result can be read as a matrix statement. The symmetric matrix of the quadratic part of $J$ in $(w,Z)$ is an affine pencil in $(x,t)$, a positive semidefinite pencil on $t\ge s$ minus one fixed rank-one square. Positivity of this difference at **every integer** $(x,t)$ with $t\ge s$ is undecidable. At a nonroot the difference is positive definite. At a root with $t=s$ it has a negative integral direction and at most one negative eigenvalue.

### A square affine matrix in nine parameters

Set $Z=xw^t$ in (3) and write $L=M_n(x)w$, keeping just the indicated slots. This is a **square** integral affine linear matrix in $x$, one equation for every slot after the first, then one output. Elimination in the monomial and multiplication order gives
$$
                   \det M_n(x)=\pm(B+s)^D P(n,x).
$$
For each integer $x$ with nonzero determinant its first inverse row has Euclidean norm at most $K$ by (4) at $t=s$. At every singular integer specialization it has an integral kernel vector with first coordinate one. Thus even for matrices with this uniform inverse-row bound at every nonsingular integer specialization, positivity of
$$
                  (K^2+1)M_n(x)^t M_n(x)-e_1 e_1^t
$$
on the full integer lattice of parameters is undecidable. The nonconstant coefficient matrices of $M_n$ are fixed. In particular the difficulty persists when at each integer parameter the form either dominates $\|M_n(x)w\|^2$ or takes a negative value at a vector with first coordinate one.

## One moving coefficient or square on a fixed region

For these versions take $u$ as a tenth coordinate of the paraboloid, using $s'=u^2+s$ and the fixed polynomial $P(u,x)$ instead of its specialization. All other coordinates remain free.

* In part 1, add $2(u-n)^2$ to the fixed objective. Keep all monomial reports, including that for the degree-one monomial $u$, but omit its copy report. Instead use a separate extra slot $w_*=u$ enforced by a linear report. Use $Z_{u,*}$ for the $u$ term of the trace. This permits the cost-one point with $u=n,t=n^2,x=0,w_*=n$, every monomial zero and truthful table. The preceding proof now gives exactly the same verdict and uniqueness on negative instances. Thus even the single linear perturbation $-4nu$ suffices, with comparison value $-2n^2$ after the constant $2n^2$ is removed.
* In part 2 include one more linear report $Z_{u,k}-n k$ in (3). Use $B,D,K$ for the fixed polynomial in ten variables. If $u\ne n$ is integral then $|k|\le |(u-n)k|\le2\sqrt{R_L}$ by the new report and the table error. If $u=n$ and $n\notin A$, use (4) as before. The proof gives coercivity and unique minimum zero at the origin on every negative input. On positive inputs use the same ray with $u=n$. The only varying term in the objective is $(K^2+1)(Z_{u,k}-n k)^2$.

Alternatively, restricting the enlarged paraboloid to the single affine slice $u=n$ gives the same two decision problems with **entirely fixed objectives**, by omitting the added square in part 1 and the extra report in part 2. On the slice the latter report is only a table error, which is already controlled by (1). In part 2 the minimum on negative inputs is then $n^4+n^2$, attained at $x=w=Z=0,t=n^2$.
