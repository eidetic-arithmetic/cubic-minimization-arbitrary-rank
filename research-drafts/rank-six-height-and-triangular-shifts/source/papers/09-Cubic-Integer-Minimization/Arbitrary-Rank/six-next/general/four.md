# Four coordinates suffice for every isolated shifted ray

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026

## 1. The remaining height input

For the variant with a varying grid and width see [the dimension-preserving argument](diagonal.md#5-the-moving-denominator-and-width). Here we isolate the integral cases and the elementary price of a third vector.

Let $p=(1,p_1,\ldots,p_{n-1})$ be real algebraic, with at least four coordinates linearly independent over $\mathbb Q$. Let $a$ be any real algebraic shift with $a_0=0$. Fix a positive rational $B$ and a positive integer $h$.

**Theorem 1.** There is a computable upper bound on $T$ for all
\[
 x\in h^{-1}\mathbb Z^n,\qquad T=x_0\ge 2,\qquad
             \|x-Tp-a\|\le B T^{-1/2}.                         \tag{1}
\]
Only the rational-point case of [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L253-L281) through dimension **four** is used. The only fourfolds are rational compactifications birational to affine four-space. In dimensions two through four the boundary is the reduced inverse image of infinity and the points have fixed bounded denominator. On curves we also use the ordinary one-place proximity inequality.

The conclusion itself follows already from the [frame theorem](https://github.com/Jason1649/Math/blob/197a99776e554e558971156270d96a90d2cbac42/research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/Ramanujan-challenges/breakthrough-secant-real-s2/cubic-minima-and-observation/Cubic-Minima-and-Observation.tex#L58-L108) or the [effective real Subspace Theorem and its shifted version](https://github.com/Jason1649/Math/blob/197a99776e554e558971156270d96a90d2cbac42/research/tensor-galois/forced-operations/Forced-Operations.tex#L696-L780). The point here is to isolate a much smaller arithmetic problem. There is no short tangent theorem, numerical Subspace Theorem, moving Grassmannian, or conjecture on logarithms in this proof. The remaining use of Theorem A is essential to the argument given here.

We make explicit which part still needs that input. After choosing four independent coordinates including the first, write $d=[\mathbb Q(p):\mathbb Q]$ for the degree of the selected tuple, and set $\sigma=1/(100d)$. The following cuts suffice.

* On every positive-dimensional integral rationally defined affine locus $W\subseteq\mathbb A^4$ of dimension $j\ge2$, compute a proper closed subset and a constant. At smooth rational points of the specified tube outside that subset, the lattice in the tangent space must have covolume at most $C T^{\sigma+j\eta}$ in the norm of §2. Only $(a,\eta)=(a,0)$ and $(0,\sigma)$ occur. The second tube has width $B' T^{-1/2+\sigma}$ with a new computable constant.
* On affine curves bound the heights of fixed-grid points approaching the marked direction. On projective curves in three-space bound rational points with projective distance $O(H^{-3/2+\sigma})$ from the mark, where $H$ is multiplicative projective height.

In the first item the input needed in dimensions three and four is just a **proper closed set containing all sufficiently late visits**. On surfaces in the shifted problem it suffices to produce one nonzero short vector. On surfaces in the homogeneous problem it suffices to prove tangency of the position vector. Section 5 gives a second, simpler version for small degrees.

## 2. The cost of a third vector

Work henceforth in the four selected coordinates. For $T\ge2$ use the Euclidean norm after applying
\[
 G_T(z)=\big(T^{-1}z_0,\ T^{1/2}(z_i-p_i z_0)_{1\le i\le3}\big).
\]
Use the induced norm $|\cdot|_T$ on each exterior power.

**Lemma 2.** Every nonzero $v\in\bigwedge^3\mathbb Z^4$ satisfies
\[
                 |v|_T\gg_p T^{3/(2d)}.                         \tag{2}
\]

**Proof.** In coordinates split along $p$ and $z_0=0$, the factors on the two types of triples are $1$ and $T^{3/2}$. Thus $\|v\|\ll |v|_T$ and $\|p\wedge v\|\ll T^{-3/2}|v|_T$. The last wedge is nonzero by independence. Clear fixed denominators of $p$ and multiply over the embeddings of its field. At all other embeddings the bound $O(\|v\|)$ suffices. This gives $1\ll T^{-3/2}|v|_T^d$. All constants are effective. $\square$

## 3. Obtaining the cuts from the height inequality

Here are details for the required form of the first cut. They adapt the [logarithmic differential calculation for the septic](../../../Infinity-and-Finite-Search/Infinity-and-Finite-Search.tex) in §§20–21. Use a smooth projective birational model $Y$ of the projective closure of $W$, with $A$ the pullback hyperplane and $D$ the reduced inverse image of infinity. Resolve the joint graph of
\[
 s=1/T,\qquad y_i=x_i-p_i T-a_i,\qquad y_i^m/s^b ,
             \qquad b/m=1/2-\eta
\]
and their coefficient conjugates, using maps to projective lines. Here $b,m$ are positive integers. Omit identically zero functions and take a resolution over $\mathbb Q$ with normal crossings $D$. The tuple of conjugate graphs admits permutation descent. A constant $T$ on $W$ is immediate. Work on a smooth dense open where the map is an isomorphism. Lower-dimensional complements enter the recursive cuts. In particular one need only treat geometrically integral loci since rational points on an integral but geometrically reducible locus lie in the component intersections.

For bounded $y$ the original projective point is $[s:1:p_{1:3}+s(a_{1:3}+y)]$. Hence the zeros of $s$ here lie in $D$. On unit vectors of the logarithmic tangent bundle in a fixed algebraic metric,
\[
                |dT|\ll T,\qquad |dy_i|\ll T^{-1/2+\eta}
                                                               \tag{3}
\]
on the tube. In the bounded chart $y_i^m=s^b u$ the vanishing order of $y_i$ on every factor of $s$ is at least the corresponding order of $s$ times $b/m$, rounded up. Factor out these powers before differentiating logarithmically. In the other chart $s^b=y_i^m u'$, all zeros of $y_i$ belong to $D$, so that $dy_i/y_i$ is logarithmic. Compactness of the closed chart regions gives (3). Resolution adds no affine divisor to the boundary.

Let $E=T_x W$ be the translated linear tangent space and $v$ a primitive exterior generator of $E\cap\mathbb Z^4$. Put $L=K_Y+D$. For a rational lift $P$ choose a generator $w$ of the determinant of the logarithmic tangent lattice from fixed integral norms at the finite places. Its archimedean norm satisfies
\[
                    \log\|w\|_\infty=h_L(P)+O(1) .
\]
The sign comes from the duality with $L$. At the finite places the image of $w$ under $\bigwedge^j dx$ has bounded denominators. Indeed, for the pulled back homogenizing section $q$ of $A$, each $q\,dx_i$ is a global logarithmic form twisted by $A$. In a local trivialization write $x_i=u_i/q$ and use $q\,dx_i=du_i-u_i\,dq/q$. At good primes $q(P)$ is a unit whenever the affine coordinates are integral, and its additional denominator cost on the fixed grid is bounded by $h$ in product. Model comparisons at the other primes cost a fixed constant. Thus the image is a nonzero multiple of $v$ by a rational number with fixed bounded denominator. By (3),
\[
             \log |v|_T\le h_L(P)+j\eta\log T+O(1).
\]
For effectivity one may express $L$ by a difference of generated bundles, compare norms of the determinant on a finite algebraic cover, and clear fixed denominators of the comparison morphisms. Real comparisons on the compact model follow by real elimination. See also the [determinant sign and comparison details](https://github.com/Jason1649/Math/blob/197a99776e554e558971156270d96a90d2cbac42/research/tensor-galois/forced-operations/Forced-Operations.tex#L655-L679).

Apply Theorem A at degree one with tolerance $\sigma$. The bundle $A$ is big, $h_A(P)=\log T+O(1)$ and the truncated count is bounded, since away from bad primes and primes dividing $h$ the projective point has affine reduction. This proves the cut
\[
                          |v|_T\ll T^{\sigma+j\eta}.             \tag{4}
\]
Project the proper exceptional set down and adjoin the discarded complement. Their images have smaller dimension. The constants and the closed sets are effective.

For an affine curve use its smooth projective normalization with the same $A,D$. Unless its projective closure contains $[0:p]$, the allowed $T$ are bounded by compact separation, effective by real elimination. Otherwise $\deg D\ge d\ge4$, by the conjugates of that point. Thus $K_Y+D$ has positive degree. Theorem A with tolerance small relative to $\deg(K_Y+D)/\deg A$ bounds the heights, including the finite exceptional set. Here and below a positive-degree bundle on a curve has an effective lower height bound by taking a globally generated power. This also gives the needed comparisons of heights for strictly unequal degree ratios.

## 4. A surface supplies the missing approximation

In dimension four the full exterior determinant is $T^{1/2}$. In dimension three use (2). Both contradict (4) above a computable threshold. We need only treat surfaces in addition to the curve cuts.

First solve the **homogeneous** problem with shift zero, width $B'T^{-1/2+\sigma}$ and integral grid. On a surface satisfying (4), the position vector $x$ has $|x|_T\ll T^\sigma$. If $x\notin E$ then $v\wedge x$ is a nonzero integral triple of cost at most $O(T^{4\sigma})$, contradicting (2). Hence $x\in E$ at every sufficiently late visit outside the cut. This is an algebraic condition. Either it gives a proper lower-dimensional locus or the surface is an affine cone. Indeed tangency of the radial vector field everywhere on the smooth open makes the prime ideal stable under the Euler derivation. Interpolation in its distinct degree eigenvalues recovers every homogeneous part of each ideal element.

An integral cone surface projects to a curve $C\subset\mathbb P^3$. The projective point $[x]$ has height $H\ll T$ and distance $O(T^{-3/2+\sigma})$ from $[p]$. Again assume the closure contains the mark. The independence of the coordinates forces $C$ to be nondegenerate. Discard singular points separately. Each fixed rational projective point has positive distance from $[p]$.

On the smooth normalization let $A$ have degree $c$ from the hyperplane class and $\Delta$ be the reduced preimage of the orbit of $[p]$. At a branch above $[p]$ let $e$ be the least positive order of a nonzero local coordinate difference in the target. A plane through $[p]$ and a distinct conjugate meets that branch and its conjugate to order at least $e$ each, so $c\ge2e$. In a small real neighborhood of this branch
\[
 \lambda_{\Delta,\infty}\ \ge\ (3/2-\sigma)e^{-1}\log H-O(1).
\]
The branch and local constants are computable by local parameters and real elimination. Theorem A gives, off a finite set,
\[
 h_K+\lambda_{\Delta,\infty}\le \epsilon \log H+O(1)
\]
by bounding the truncated count by $h_\Delta-\lambda_{\Delta,\infty}+O(1)$. Here $K$ is canonical on the normalization. For any rational $\epsilon>0$ we have $h_K\ge-(2/c+\epsilon)\log H-O(1)$ by degree. Since $(3/2-\sigma)/e>2/c$, small effective $\epsilon$ bounds $H$. The resulting finitely many projective points all miss the mark and hence bound $T$. This proves the homogeneous assertion by dimension descent.

Now take the original **shifted** problem. On a surface (4) with $\eta=0$ gives an integral $z\ne0$ by the planar lattice theorem,
\[
        |z|_T\ll T^{\sigma/2},\qquad
        |z_0|\ll T^{1+\sigma/2},\qquad
        \|z-pz_0\|\ll T^{-1/2+\sigma/2}.
\]
For large $T$ we have $z_0\ne0$. Change sign to make $U=z_0>0$. Then
\[
                   \|z-pU\|\ll U^{-1/2+\sigma}
\]
since $(1+\sigma/2)(1/2-\sigma)<1/2-\sigma/2$. Apply the homogeneous assertion with the computed width. It bounds $U$, so only finitely many $z$ remain, including the case $U=1$. They all have positive error by independence. The earlier estimate bounds $T$. Every exceptional locus in this argument drops dimension, and bounded-height points require only finite enumeration. This proves Theorem 1.

## 5. Rank six and the small-degree simplification

In six independent coordinates, for a mark of degree $d\le11$, the surfaces can also be cut by a direct product. Use all six coordinates in the norm and the same logarithmic calculation. For a rational tangent $j$-plane $E$ in $n$ coordinates, complete its primitive exterior generator $v$ to a nonzero determinant with $n-j$ distinct conjugates of $p$. This is possible because the conjugates span the whole space. In the normal-closure product, each determinant is nonzero. The physical vector $p$ belongs to the completing columns in exactly a fraction $(n-j)/d$ of the factors. In those factors the bound is $O(T^{-j/2}|v|_T)$, since any longitudinal component dies. In all others it is $O(T^{(3-j)/2}|v|_T)$. The product is bounded below by a fixed positive constant by integrality after fixed scaling. Therefore
\[
                  |v|_T\gg T^{(j-3)/2+3(n-j)/(2d)}.             \tag{5}
\]
For $j=2,n=6$ the exponent is at least $1/22$. This argument extends the split-frame determinant estimate in [*Infinity and finite search*, §21](../../../Infinity-and-Finite-Search/Infinity-and-Finite-Search.tex). It needs no information about the incidence of the conjugates beyond spanning.

To keep the fourfold ceiling first impose the four-coordinate cuts of §3 on **each** projection containing $x_0$ and three other coordinates. A component with nonconstant $x_0$ in the simultaneous preimage has dimension at most three. Each triple of other coordinates is dependent over $\mathbb Q(x_0)$ on it. Now (5) and (4) in the six ambient coordinates dispose of its threefolds and surfaces. Affine curves use §3. Thus only fixed-grid integral cuts are needed here, without the auxiliary homogeneous problem or the projective curve estimate. More generally this simplification works for $d<3(n-2)$ in $n$ independent coordinates.

**Corollary 3.** Exact integer minimization of a rational cubic on a rational polyhedron of recession rank at most six follows with only the integral cuts through dimension four above as the additional height input to the classical rank-five and rank-six geometric reductions.

Indeed the [assembly in *Cubic minima and the arithmetic of observation*, §3](https://github.com/Jason1649/Math/blob/197a99776e554e558971156270d96a90d2cbac42/research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/Ramanujan-challenges/breakthrough-secant-real-s2/cubic-minima-and-observation/Cubic-Minima-and-Observation.tex#L89-L108) uses the shifted tube exactly on a full-support isolated ray of full rational span. Proper supports use [the quintary-face argument](https://github.com/Jason1649/Math/blob/197a99776e554e558971156270d96a90d2cbac42/research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Cubic-Integer-Optimization/10-Recession-Dimension-Five/Addendum-Septic-Boundaries-and-Polar-Base-Loci/manuscript.tex#L178-L270) and [the norm-face argument](https://github.com/Jason1649/Math/blob/197a99776e554e558971156270d96a90d2cbac42/research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Cubic-Integer-Optimization/10-Recession-Dimension-Five/Addendum-Norm-Faces-and-Nonic-Nodes/manuscript.tex#L18-L88), including approaches from off the face. The latter compares the preferred minimizer at fixed normal coordinates. A proper rational carrier with bounded transverse distance gives boundedly many rational slices of rank at most five. The full-carrier two-space is treated in the quintary-face paper. At a full isolated ray the transverse quadratic form is positive definite. Completing its square on a fixed sublevel gives a bounded cutoff for positive slope, unboundedness for negative slope and precisely (1) at zero slope. The [node-orbit bound](https://github.com/Jason1649/Math/blob/197a99776e554e558971156270d96a90d2cbac42/research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Cubic-Integer-Optimization/10-Recession-Dimension-Five/Addendum-Norm-Faces-and-Nonic-Nodes/manuscript.tex#L198-L203) gives $d\in\{7,9,11\}$. Hence (5) applies even without any subsequent exclusions of orbit types. The incumbent, rational slices, compact cover and unboundedness test give emptiness, unboundedness below or an attained exact minimum.

This leaves a sharp distinction for a classical proof. Equation (5) is elementary but only measures how expensive a tangent determinant **would be**. Obtaining a proper algebraic cut in place of (4) on arbitrary affine loci still requires arithmetic information about the actual integral points. The [shifted triangle obstruction](triangle.md#1-what-persists-at-rank-six) shows why simply reading off bounded polynomial norms from the real end cannot supply that information.
