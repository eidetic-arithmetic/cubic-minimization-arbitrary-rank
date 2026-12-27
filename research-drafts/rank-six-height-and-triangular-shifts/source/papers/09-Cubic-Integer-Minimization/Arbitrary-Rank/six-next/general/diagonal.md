# Effective linear exceptions without increasing the dimension

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026

## 1. A uniform statement for arbitrary scales

Let $V=\mathbb Q^n$ have lattice $\mathbb Z^n$, and fix an invertible real algebraic matrix $A$ of size $n$. A list of arbitrary positive numbers $t_i$ gives the Euclidean norm after applying
\[
                          G=\operatorname{diag}(t_i)A.
\]
For a rational subspace $U$ write $c(U)$ for the logarithm of the covolume of $U\cap\mathbb Z^n$ in this norm. Thus $c(0)=0$ and $c(V)=\log|\det G|$. Write $H(P)=\log\max(2,\|x\|_\infty)$ for the **logarithmic** height of a rational line $P=\langle x\rangle$ with primitive generator $x$.

**Theorem 1.** For any rational $\epsilon>0$ one can compute a constant and a finite list of proper rational subspaces such that
\[
                c(V)-n c(P)\le\epsilon H(P)+C                  \tag{1}
\]
outside the list, simultaneously for **all** $t_i$. Only the rational-point inequality in [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L253-L281) through dimension $n-1$ enters. More precisely the required inequality is
\[
              h_K+\lambda_{D,\infty}\le\delta h_{\mathcal A}+O(1) \tag{2}
\]
off a computable proper closed set, on smooth projective resolutions of images of subvarieties of $\mathbb P(V)$ and of the smaller projective spaces in induction. Here $\mathcal A$ is big and $D$ is reduced with geometric normal crossings. All constants in this note are effective for the fixed input.

This gives the effective real Subspace Theorem by taking $t_i=1/|(Ax)_i|$ where defined and treating zero factors separately. For nonprimitive inputs a common integral multiplier only increases the product and the height. Compare the [earlier proof from gaps in successive minima](https://github.com/Jason1649/Math/blob/4b15314178cc04d6bcfd5fd9a154e304d234c506/research/tensor-galois/forced-operations/Forced-Operations.tex#L612-L720). There the gap plane and the approximating scales were new variables. Here the first plane is the input line. A plane that can still move supplies a short tangent determinant. We show that this forces a better plane obtained by **rational functions of the same point**. A bounded number of replacements gives either a fixed plane or a drop in the dimension of the locus of inputs. Section 5 gives the moving-grid bounds on shifted rays.

## 2. The cost of motion

Use induced Euclidean metrics and saturated lattices for subspaces, projected lattices with quotient metrics for quotients and the dual conventions on duals. We use the same $c$ notation on these spaces. Determinant costs add exactly in a subspace and its quotient, and change sign under duality. For a rational nonzero vector $v$ in any such space let $h(v)$ denote the log norm of a primitive generator of its rational line. On a tensor product or exterior power take the natural integral lattice and Euclidean product or exterior norm.

Let $X$ be a positive-dimensional integral rationally defined locus in $\mathbb P(V)$, and let $E(P)$ be a rational map on $X$ to $\operatorname{Gr}(k,V)$ with image closure $Y$ of dimension $j>0$. Work throughout on a dense open where $E$ is defined and the image point is smooth on $Y$. Write
\[
 u=\det T_{E(P)}Y \ \subseteq\
        \bigwedge^j\big(E(P)^\vee\otimes (V/E(P))\big).          \tag{3}
\]
We also write $u$ for a nonzero vector on this line. It can be chosen rationally on a dense open of $X$.

**Lemma 2.** For each rational $\eta>0$, outside a computable proper closed subset of $X$,
\[
                  h(u)\le \eta H(P)+O(1)                       \tag{4}
\]
for all rational $P$ and every choice of the scales.

**Proof.** Resolve $Y$ projectively over $\mathbb Q$. Use the reduced total transform $D$ of the zeros of the non-identically-zero coordinates of $(\bigwedge^k A)w$ and their conjugates, where $w$ is the Plücker vector. Use a log resolution so that $D$ has geometric normal crossings. Denote the smooth model by $M$, its map to the Grassmannian by $f$, and the pullback of the Plücker bundle by $\mathcal A$. Discard a closed set to work where the map to $Y$ is an isomorphism. Write $R$ for the lift. The height $h_{\mathcal A}(R)$ is at most $C_X(1+H(P))$ by the fixed rational presentation of $E$.

The differential of $f$ at infinity as a map from $T_M(-\log D)$ in a fixed metric to the Grassmannian with metric $G$ is bounded uniformly in all the scales. To see this use the scaled Plücker coordinates $t_I w'_I$, where $t_I=\prod_{i\in I}t_i$ and $w'=(\bigwedge^k A)w$. Use a largest coordinate $J$ for the chart. Every nonzero chart ratio has absolute value at most one and logarithmic differential
\[
                         d\log(w'_I/w'_J),
\]
a fixed global logarithmic form. The derivative estimate holds with the scales frozen at the point. The projective metric of the Plücker embedding equals the Hilbert–Schmidt metric on $\operatorname{Hom}(E,V/E)$, as one sees in orthonormal graph coordinates. This proves the bound.

At finite places use **ordinary** tangent lattices. The top differential sends a generator $v$ of the ordinary tangent determinant lattice at $R$ into the lattice in (3) up to a fixed denominator. Indeed the ordinary differential is a regular bundle map on a proper variety and the Grassmannian tangent lattice is exactly the integral Hom in (3), by saturated graph coordinates. Spread out to obtain integrality at all good places and clear fixed denominators on a finite model cover at the others. In an ordinary fixed real metric $\log\|v\|=h_{K_M}(R)+O(1)$ by duality. Measuring this same $v$ in the log tangent determinant costs an additional $\lambda_{D,\infty}(R)+O(1)$, since the determinant of the log tangent inclusion is a local equation for the reduced divisor. Primitivizing the image can therefore give at most
\[
                  h(u)\le h_{K_M}(R)+\lambda_{D,\infty}(R)+O(1).
\]
For details on computing comparisons one can use generated bundle presentations as in the [determinant calculation for gap planes](https://github.com/Jason1649/Math/blob/4b15314178cc04d6bcfd5fd9a154e304d234c506/research/tensor-galois/forced-operations/Forced-Operations.tex#L655-L679). Clear denominators of the fixed algebraic maps and bound real metric comparisons on compact charts by real elimination.

Apply Theorem A with degree one and $\delta C_X<\eta$. The truncated count is at most $h_D-\lambda_{D,\infty}+O(1)$ by comparison with the full finite count, giving (2). Push the exceptional set down to $Y$, adjoin the discarded complement, and pull back to the open domain of $E$ on $X$. Its closure together with the indeterminacy locus is proper by dominance onto $Y$. This proves (4). $\square$

## 3. Two flags from one tensor

Here is the algebraic step that makes it possible to avoid auxiliary variables. It uses only the ordinary geometric Hilbert–Mumford criterion for an affine representation of a reductive group in characteristic zero.

**Lemma 3.** Let $C,B$ be vector spaces over $\mathbb Q(X)$ and $u\ne0$ in $\bigwedge^j(C\otimes B)$ with $j>0$. One can compute flags over $\mathbb Q(X)$
\[
  0=C_0\subset\cdots\subset C_s=C,\qquad
  0=B_0\subset\cdots\subset B_l=B
\]
and nonnegative rational weights $\alpha_i,\beta_i$ decreasing on their respective lists, with
\[
 \sum_i\alpha_i\dim\operatorname{gr}_i C
 =\sum_i\beta_i\dim\operatorname{gr}_i B=j.
\]
Here $\operatorname{gr}_i$ is the quotient of term $i$ by term $i-1$. Off a computable proper closed subset, at every rational specialization with **any** Euclidean metrics and lattices on the two factors,
\[
 h(u)\ \ge\ \sum_i\alpha_i c(\operatorname{gr}_i C)
                +\sum_i\beta_i c(\operatorname{gr}_i B)-O(1).   \tag{5}
\]
The error is independent of both lattices and both metrics. In particular if $c(C_i)\ge a\dim C_i$ and $c(B_i)\ge b\dim B_i$ then
$h(u)\ge j(a+b)-O(1)$, by summation by parts.

**Proof.** First construct flags over the algebraic closure. In any pair of bases, each exterior basis vector in the support of $u$ has an incidence vector $m$. Its entries count occurrences of each basis index of $C$ and then of $B$ among the $j$ pairs. Both sums are $j$. Let $q$ be the point closest to zero in the convex hull of these $m$.
It is rational, nonnegative and nonzero. There are only finitely many possible supports. Choose bases maximizing $\|q\|$, and sort each list of coordinates of $q$ in decreasing order, grouping equal weights to give the two flags.

To check descent observe that
\[
           \max_{\|z\|=1}\min_{m\text{ in support}} m\cdot z=\|q\|.
\]
Indeed $m\cdot q\ge\|q\|^2$, and $q$ is a convex combination of the incidences. The lower bound on weight in a filtered tensor is intrinsic to its two weighted flags. In any adapted bases the span of basis vectors of weight at least a given number is unchanged, by triangularity. Any two flags on one space can be split simultaneously by a basis, by choosing complements in their pairwise intersections. Thus two maximizing pairs of flags can be tested in the same pair of bases, using the respective weights on the common vectors. If the two unit weight vectors differed, their average would be shorter and still attain at least the positive maximum. Renormalizing contradicts maximality. The weighted flags are unique, hence defined over $\mathbb Q(X)$ by Galois descent.

All components have weight at least $\|q\|^2$ under $q$. Take the initial part $\bar u$ at equality in the associated graded. It is nonzero. In **any** choice of bases of the graded pieces, the convex hull of its incidences contains $q$. Otherwise for some vector $z$ every initial incidence satisfies $m\cdot z>q\cdot z$. Use lifts of these graded bases and perturb $q$ to $q+t z$. For small positive $t$, the minimum of $m\cdot(q+t z)/\|q+t z\|$ over the full support increases strictly. This follows by differentiation on the equality set, and the other weights have a strict gap. The increase contradicts the choice of $q$.

Let the Levi group be the product of the general linear groups on the graded pieces. Take the primitive determinant character $\chi$ with exponents a positive multiple of the block weights $\alpha_i,\beta_i$ of $q$. Its kernel is reductive. Each one-parameter subgroup of this kernel diagonalizes in graded bases with a weight vector perpendicular to $q$. The convex hull property rules out strictly positive weights throughout the initial support. By Hilbert–Mumford the orbit closure of $\bar u$ under the kernel misses zero. Therefore a homogeneous invariant of the kernel, of some positive degree $d$, is nonzero there. Explicitly one separates zero and the closed invariant orbit closure by an invariant polynomial, subtracts its constant and takes a homogeneous component nonzero at $\bar u$.

Choose a character component nonzero at $\bar u$ under the quotient torus. This gives a polynomial $F$ on the weight-$\|q\|^2$ space satisfying
\[
 F(gv)=F(v)\prod_i\det(g_{C,i})^{d\alpha_i}
                     \prod_i\det(g_{B,i})^{d\beta_i}.             \tag{6}
\]
Indeed the character must be a power of $\chi$ and the scalar on the whole $C$ acts by the power $dj$ on the polynomial values. This fixes the stated multiple, with integral exponents. In standard graded coordinates this polynomial may be taken with integral coefficients. The equivariance is a linear system over $\mathbb Q$, and some rational basis element of its solution space has nonzero evaluation. This also gives an effective construction without computing the optimizing bases. Enumerate rational-function flags with rational weights as above and degrees $d$, testing the weight bound, (6) and nonvanishing at the initial part by exact operations in the function field. Existence proves termination. Remove poles and rank failures and the zero set of the nonvanishing certificate in the chosen frames.

At a rational specialization take the primitive lattice generator of the line of $u$. In integral bases adapted to the saturated flags its initial part is integral and $F$ there is a nonzero integer. The nonvanishing is independent of the choice of graded bases by (6). Pass on the graded pieces from integral to orthonormal coordinates. The absolute determinants of the coordinate maps are the exponentials of the respective costs. Thus (6) gives at least the exponential of $d$ times the two sums in (5) as a lower bound on the absolute value of $F$ in orthonormal coordinates. With orthogonal splittings the initial part is an orthogonal projection because all lower components vanish. Its norm is at most $\exp h(u)$. The coefficient sum of $F$ times $\exp(d h(u))$ bounds the same value above. This proves (5). $\square$

## 4. Descent without adjoining a plane

**Proof of Theorem 1.** Induct on $n$, with (1) identically true for $n=1$. For the given $n$ discard the rational subspaces on which some coordinate of $Ax$ is zero, found by expansion in a number field basis. For fixed $P$ the left side of (1) is largest at $t_i=1/|(Ax)_i|$ by the arithmetic-geometric mean inequality. It suffices to work there. Rescale $G$ by a common factor so that $c(P)=0$, leaving the left side unchanged. In this normalization
\[
           c(U)\ge -C_0 H(P) \quad\text{for every rational }U.    \tag{7}
\]
In fact $\|G^{-1}\|\ll\exp H(P)$, since $|(Ax)_i|\ll\exp H(P)$, and a primitive integral exterior vector has ordinary length at least one. No lower bound on the nonzero algebraic evaluations is needed.

Put $H=H(P)$ and $\tau=\epsilon/(4n^2)$. Seek to cover points with $c(V)>\epsilon H$. We work on an integral closed locus $X\subseteq\mathbb P(V)$, starting with the full space. Lower-dimensional exceptions restart the argument on each component. At dimension zero enumerate the rational points and use their lines. If a locus integral over $\mathbb Q$ splits geometrically, its rational points lie in the component intersections, which are lower-dimensional.

Maintain a plane $E=E(P)$ given by a fixed rational map on $X$ and having
\[
              \Phi(E)=c(E)-\tau(\dim E)^2 H<0 .
\]
Start with $E=P$. Neither $0$ nor $V$ is eligible. Suppose first that $E$ varies, of rank $k$, with $B=V/E$ and $C=E^\vee$. Take the rational-function flags of Lemma 3 for the tangent determinant (3). We obtain a finite list of replacements on $X$.
* the annihilators $E'\subset E$ of the nonzero terms $C_i$,
* the inverse images $W\supset E$ of the nonzero terms $B_i$.

Apply Lemma 2 with $\eta=\tau$ and remove all proper closed exceptions in both lemmas for separate dimension descent. If no listed plane decreases $\Phi$ by at least $\tau H/4$, then for all terms
\[
 \begin{aligned}
 c(C_i)&=c(E')-c(E)
           \ge -\big(2k-1+\tfrac14\big)\tau H\dim C_i,\\
 c(B_i)&=c(W)-c(E)
           \ge  \big(2k+1-\tfrac14\big)\tau H\dim B_i.
 \end{aligned}
\]
These follow by subtracting the two squares in the potential and using $\dim E'<k<\dim W$.
Lemma 3 now gives $h(u)\ge(3j/2)\tau H-O(1)$, contradicting (4) for large $H$. Thus at least one replacement works. Branch over the list, retaining the decrease as a condition on the points covered by each branch. No decision about which inequalities hold at a generic point is needed. By (7) a chain of decreases at fixed $X$ has length at most $4(C_0+\tau n^2)/\tau$. The maps used along all these branches are fixed rational maps on the original locus.

It remains to handle a **constant** plane $E$ of rank $k$. It is rational, since we are on a geometrically integral locus over $\mathbb Q$. Include $E$ in the answer. For $P$ outside $E$ let $P'$ be its image in the fixed quotient $B$, with lattice and quotient norm as before. Projection of a primitive vector and division by any common factor give
\[
 c_B(P')\le0,\qquad H(P')\le H+O(1),\qquad
 c_B(B)=c(V)-c(E)>\tfrac34\epsilon H.                          \tag{8}
\]
For the last inequality use $\Phi(E)<0$. The projected plane $P'$ may have height much smaller than $P$.

In fixed integral coordinates on $B$ its quotient norm is the Euclidean length of the array
\[
              \frac{(\bigwedge^{k+1}G)(w_E\wedge z)}
                   {\|(\bigwedge^k G)w_E\|},
\]
where $w_E$ is a fixed primitive exterior generator and $z$ a fixed linear lift of the input. These are fixed real algebraic rows times arbitrary positive scalars. Order the rows by decreasing scalar and greedily keep independent rows. Each discarded scaled row is a bounded combination of earlier retained scaled rows, since the unscaled dependencies are fixed and the scalar ratios are at most one. Thus a member of a finite computable collection of square systems has norm equivalent to this norm with a uniform factor.

Apply (1) in dimension $n-k$ with $\epsilon/2$ to all these systems. The uniformity for all scales is used here, because of possible loss of height in projection. Norm equivalence contributes only a fixed additive constant. Away from the inverse images of the proper linear exceptions (8) now bounds $H$. The inverse images are proper rational subspaces of $V$.

This closes the three inductions. Rank drops for a constant plane, dimension drops on each discarded locus, and the bounded chain of replacements handles the remaining calls. All bounded-height remainders can be covered by finite enumeration. $\square$

**Which varieties have the top dimension?** At $X=\mathbb P(V)$ the starting plane $P$ gives $u=\det\operatorname{Hom}(P,V/P)$. Its cost is exactly $c(V)-n c(P)$ by determinants. Thus Lemma 2 already gives (1) there off its closed exception. In dimension $n-1$ one needs only the log resolution of the conjugate hyperplane arrangement in $\mathbb P^{n-1}$. Every subsequent call has dimension at most $n-2$.

## 5. The moving denominator and width

Let $p=(1,p_1,\ldots,p_{n-1})$ have $n\ge2$ real algebraic coordinates independent over $\mathbb Q$. Fix real algebraic $a$ with $a_0=0$ and rational $\beta>1/(n-1)$. Put $e=(n-1)\beta-1$. For every rational $\rho>0$ one can compute $C_\rho$ such that for **all** $m\in\mathbb Z_{\ge1}$, $B\ge1$ and
\[
      x\in m^{-1}\mathbb Z^n,\quad T=x_0\ge2,\quad
                        \|x-Tp-a\|\le BT^{-\beta}
\]
one has
\[
             T\le C_\rho\,m^{(n+1)/e+\rho}B^{(n-1)/e+\rho}.     \tag{9}
\]
Only (2) through dimension $n$ enters.

Indeed $BT^{-\beta}\ge T$ gives the result directly. Otherwise use the $n+1$ forms $m,mT,m(x_i-p_i T-a_i)$ on the integral vector $(m,mx)$. Its multiplicative height is $O(mT)$ and the product is at most $m^{n+1}B^{n-1}T^{-e}$. Theorem 1 with a sufficiently small positive tolerance $\delta<e$ gives
\[
             T^{e-\delta}\ll m^{n+1+\delta}B^{n-1}
\]
off the proper linear exceptions, by the product formulation in §1.
Choose $\delta$ so both resulting exponents fit (9). Each proper linear exception slices at first coordinate one into the empty set or a proper rational affine space. A nonzero rational normal $\ell$ has $\ell(p)\ne0$. Hence on that slice $T\ll 1+BT^{-\beta}$, which is stronger than required. This direct treatment of the exceptions eliminates a separate $2/\beta$ in the denominator exponent of the [general affine-space bound](https://github.com/Jason1649/Math/blob/4b15314178cc04d6bcfd5fd9a154e304d234c506/research/tensor-galois/forced-operations/Forced-Operations.tex#L748-L780).

For cubic minimization $\beta=1/2$. Selecting four independent coordinates including $x_0$ gives $T\ll_\rho m^{10+\rho}B^{6+\rho}$ through dimension four. Six independent coordinates give $T\ll_\rho m^{14/3+\rho}B^{10/3+\rho}$ through dimension six. With a fixed grid and width and six independent coordinates of degree at most eleven the [integral version](four.md#5-rank-six-and-the-small-degree-simplification) still needs less of the height inequality. For general shifted subspaces satisfying strict deficiency, the [affine induction](https://github.com/Jason1649/Math/blob/4b15314178cc04d6bcfd5fd9a154e304d234c506/research/tensor-galois/forced-operations/Forced-Operations.tex#L748-L780) applies verbatim with Theorem 1, so the dimension ceiling is again the original affine dimension.

This argument produces computable constants through (2). Deriving elementary size bounds for those constants requires a quantitative form of the cuts, or a different way of obtaining them. In particular (9) alone gives no uniform complexity estimate as the algebraic input varies.
