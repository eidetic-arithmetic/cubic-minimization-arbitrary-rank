# A gap estimate using only the observed planes

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Arithmetic scales](../../../../research/tensor-galois/forced-operations/Arithmetic-Scales.tex#L87-L151) · [Prime recovery for the triangle](../six-next/dec26/fixed-joint.md#3-recovering-denominator-primes) · [Checks](check_observed_planes.py)

## A theorem with no height budget on the scales

Take a fixed finite number of experiments, each in a fixed dimension $n$. In each experiment prescribe
$$
               G_v=\operatorname{diag}(s_{v1},\ldots,s_{vn}) A_v
$$
at the rational places $v$. The $s_{vj}$ are arbitrary positive real numbers at infinity and arbitrary powers of $p$ at $v=p$. The $A_v$ are chosen from a list of bounded length of invertible algebraic matrices of bounded degree, using any local embeddings putting their entries in $\mathbf Q_v$. Include the identity in the list. Require $G_p=I$ outside a finite set. We can also allow integral isometries there.

The list can vary with the record. Write $a$ for the sum of the absolute logarithmic heights of its entries, including all experiments. These data have the usual finite algebraic presentations. For effectivity it suffices to use real algebraic scales at infinity. Every strict gap and strict violation with arbitrary real scales persists under a sufficiently small perturbation to such scales.

The lattice is the set of $z\in\mathbf Q^n$ with $G_p z\in\mathbf Z_p^n$ at every $p$, measured by $\|G_\infty z\|_2$. In each experiment mark a strict gap after index $b$, $1\le b<n$, of the successive minima. Write
$$
 R=\lambda_{b+1}/\lambda_b,\qquad
 E=\operatorname{span}_{\mathbf Q}\{z\text{ in the lattice}:\|G_\infty z\|\le\lambda_b\}.
$$
We use subscripts $i$ for experiments. Take primitive integral Plücker coordinates $w_i$ of $E_i$ and put $h_i=\log\|w_i\|_\infty$ in the ordinary maximum norm. The height parameter is $H=\sum_i h_i$.

Here is the prime count. Fix any finite list $S_0$ of free primes. Ignore also primes where one of the selected $A_p$ is not in $\operatorname{GL}_n(\mathbf Z_p)$. These latter exceptions have total log weight $O(1+a)$ by the height bounds for entries and inverse entries, summed over the bounded list of conjugates. At a remaining prime and in one experiment put
$$
              z=(\bigwedge^b A_p)w,\qquad s_I=\prod_{j\in I}s_{pj}.
$$
Among $I$ with $z_I\ne0$ maximize $|s_I|_p$. Charge the prime if **all** maximizing $z_I$ are nonunits. Use the **union** over the experiments, counting each charged prime once, and put $N=\sum_{p\text{ charged}}\log p$. Thus a large change of scale can cost nothing. The maximum is over the nonzero coordinates before taking their sizes into account. Equivalently the charge occurs exactly when
$$
             \max_I |s_I z_I|_p<\max_{I:z_I\ne0}|s_I|_p .
$$
The total satisfies $N\ll 1+a+H$ by summing over the nonzero algebraic Plücker coordinates for the finite list before any rescaling, using their heights and the product formula.

**Gap theorem.** For every rational $\epsilon>0$ there is a computable $C$, depending only on the bounds, dimensions, number of experiments, $S_0$ and $\epsilon$, such that
$$
 \min_i \log R_i>N+\epsilon H+C a^+,\qquad a^+=\log 2+a             \tag{1}
$$
forces the following conclusions.

1. $H\le C a^+$.
2. In each experiment $E$ is the unique rational space at a strict vertex of the [compressed polygon](#recognizing-the-plane). In particular for fixed matrices there is a computable finite catalogue independent of the scales, the active primes and $\epsilon$.

The same claims apply to any subcollection, with its own $H,N$. One can put the height cost on the outputs even when the local scales and the set of primes have arbitrarily large descriptions. In the [clock version](../../../../research/tensor-galois/forced-operations/Arithmetic-Scales.tex#L131-L149) the error uses the sum of the clock heights, and the prime charge uses the union of their supports. Here many nonzero valuations of clocks need never be counted.

There is also a joint bound measuring how many coordinates can vary independently. Choose $r_i\ge0$ affine Plücker coordinates of each plane, using any one nonzero pivot per plane, with $\sum r_i>0$. For rational $\epsilon,\eta>0$ one can compute $C,D$ such that
$$
             \sum_i r_i\log R_i > N+\epsilon H+C a^+              \tag{2}
$$
forces a **nonzero integer polynomial relation** among the selected coordinates of total degree at most $D$ and logarithmic coefficient maximum at most $\eta H+C a^+$. In particular repetitions or algebraic dependencies cannot be used to charge several independent changes.

The arithmetic input is OpenAI's joint prime count via its logarithmic Jacobian estimate and proof search. We use no general Vojta inequality or resolution of singularities. The main point is local. A change from one integral Grassmann chart to another can force us to include a denominator prime even where the scaling costs nothing. We recover exactly that prime from an extra derivative, including when the *ordinary* Jacobian at the new chart is a unit or is small.

## The common failure and its tangent space

Use the [recursive theory and proof search](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L795-L888) of OpenAI, *Vojta's conjecture and strong Bombieri–Lang*. First prove the height assertion of (1), then prove (2), in each case by excluding a common witness in a countably saturated model for all standard constants. Candidates are positive integers $C$ or pairs $C,D$ ordered componentwise. Failure for the componentwise maximum gives a common failure. These are uniform numerical tests. Lattice bases at finite primes use congruences and denominators, successive minima for an algebraic real norm use finite enumeration after a norm comparison, and rational linear combinations of the logarithms in the tests compare products of positive algebraic numbers. The relation search for bounded $D$ and coefficient maximum is finite.

In a common failure $H$ is unlimited and $a=o(H)$. For (1) this follows from failure of the height bound. For (2) use the linear relation for any single selected rational coordinate, of coefficient height at most $H$.

Use the [fields of small and bounded height](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L931-L1042)
$$
 k=\{u\in{}^*\mathbf Q:h(u)=o(H)\},\qquad
 L=\{u\in{}^*\mathbf Q:h(u)=O(H)\}.
$$
The matrices and all their conjugates are algebraic over $k$, by taking the coefficients of their minimal polynomials. Put $F=k(E_1,\ldots,E_m)\subset L$ using the affine Plücker ratios. Then $d=\operatorname{trdeg}_k F>0$. Otherwise all ratios would have height $o(H)$ by the rational root bound. Clearing their bounded number of denominators would give $H=o(H)$. For (2) the selected ratios are independent over $k$, since any dependence could be cleared to an integer relation of standard degree and coefficient height $o(H)$. Extend them to a transcendence basis $x=(x_1,\ldots,x_d)$ chosen from the ratios. For (1) take any such basis.

Let $T_i=\operatorname{Hom}(E_i,\mathbf Q^{n_i}/E_i)$ with scalars extended to the internal rationals. Its metric at $v$ is the Grassmann tangent metric after applying $G_{iv}$, treating that matrix as **frozen** at the point. Thus the finite unit ball uses the sublattice and quotient lattice of the measured lattice. The real norm is Hilbert–Schmidt with the corresponding subspace and quotient norms. Use the direct sum and its exterior powers, Euclidean at infinity and lattice norms elsewhere.

Wedge the $d$ partial derivatives of the tuple of planes in the coordinates $x$, over $k$. The resulting vector
$$
                 B\in\bigwedge^d\left(\bigoplus_i T_i\right)
$$
is nonzero. Indeed the differentials of $x$ are a basis, and all the functions used for $x$ are coordinates of those planes. This is an internal rational vector in rational frames, since each derivative in the finitely generated extension belongs to $F$. The multidegree component with $d_i$ equal to the number of $x$ coordinates from plane $i$ is nonzero by the identity minor. In (2) we have $d_i\ge r_i$.

The [small dual tests and product formula](../../../../research/tensor-galois/forced-operations/Arithmetic-Scales.tex#L151-L184) give
$$
              \sum_i d_i\log R_i-O(1)
                  \le\sum_v\log\|B\|_v.                          \tag{3}
$$
For clarity, in each Hom lattice, a map carrying the sublattice to the quotient lattice has length at least $c_n R$ unless zero. The short vectors span the domain and a nonzero quotient vector has length at least $c_n\lambda_{b+1}$. For the latter take vectors attaining successive minima. Their normalized columns have determinant bounded below and the index is bounded above by Minkowski's second theorem. A vector outside the first span therefore has a coefficient bounded away from zero on a later column. Applying the same argument in the Hom lattice gives spanning integral dual tests of norm $O(1/R)$ by clearing the bounded index. Choose a product of wedges of these tests nonzero on the indicated component. At every finite prime it is integral for the measured lattice. The product formula for the **same** nonzero pairing proves (3).

## One prime for the whole tuple

For any standard finite list of algebraic charts $f=(f_1,\ldots,f_d)$ over $k(x)$ put
$$
              J_f=\frac{\bigwedge_j d\log f_j}{\bigwedge_j dx_j}.
$$
Use [OpenAI's local maximum of logarithmic Jacobians](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L4278-L4329), [conclusion for algebraic charts](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L4742-L4755). For any internal finite set $S$ of places containing infinity and all denominator primes of $x$, with finite prime weight $O(H)$, one has
$$
        \sum_{v\in S}\log \max_f |J_f|_v
                    \le \sum_{p\in S,\ p<\infty}\log p+o(H).    \tag{4}
$$
This is the part proved from the [joint count on products of marked lines](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L1223-L1257). We use only charts with nonzero Jacobian, with the evaluation embedding of the finitely many functions in the internal algebraic closure and one internal choice of extensions of the absolute values.

**Every place.** Use the Plücker embedding and at each plane pivot on a largest measured coordinate. A chart coordinate has value
$$
                  \frac{s_I}{s_J}\,\frac{z_I}{z_J},
         \qquad z=(\bigwedge^b A_v)w.
$$
For its differential on our tuple multiply the value by $d\log(z_I/z_J)$. The matrix entries are algebraic constants over $k$, and we differentiate before applying the chosen diagonal scaling. There is no differentiation of the scales, including when they depend on the record. A ratio zero at this generic tuple is the zero element of the function field extension and its differential vanishes. Only the ratios need belong to that extension, since the scalar of $w$ cancels.

The differential metric of Plücker agrees with the Hom metric. This follows at infinity by taking orthonormal bases adapted to the plane and at finite places by extending a saturated basis to an integral basis. In largest-coordinate charts the finite tangent norm is exactly the maximum of the coordinate derivatives, also on exterior powers by the same basis argument. At infinity comparison with the coordinate norm costs only a dimensional constant. Thus
$$
                 \|B\|_v\le c_v\max_f |J_f|_v,                  \tag{5}
$$
where $c_p=1$ and $c_\infty=O(1)$. Use all $d$-selections of nonzero unscaled chart ratios, allowing all pivots, listed matrices and all their conjugates. These form a standard finite list even when the local embeddings differ between experiments. Including all conjugates implements every local choice for the same extended absolute value.

**Primes with no charge.** Suppose $p$ is good and uncharged, outside $S_0$. In each experiment $A_p$ is an isometry and we may pivot at a unit $z_J$ maximizing $|s_J|_p$ among nonzero coordinates. All nonzero-coordinate derivatives are multiplied by scalars of absolute value at most one. Derivatives of the missing coordinates vanish as above. Hence
$$
                        \|B\|_p\le\|B\|_{p,0},                   \tag{6}
$$
where $0$ means the ordinary tangent metric with no matrix or scale at any plane. This comparison need hold only on our actual wedge. At a zero coordinate an arbitrary ambient tangent could be highly expanded.

Take $S$ to include infinity, denominator primes of $x$, $S_0$, nonisometry primes of the selected $A_p$, charged primes and all primes where $\|B\|_{p,0}>1$, and no others. It has weight $O(H)$. Indeed every ordinary chart derivative minor belongs to $F\subset L$ and there are only finitely many. All place sets and sums use only the fixed lists of evaluated elements, so are internal. Outside $S$ the left side of (6) is at most one.

At each uncharged prime of $S$ other than the free and exceptional primes choose ordinary largest-coordinate charts for the planes and a $d$-selection $u$ of their affine coordinates attaining $\|B\|_{p,0}$. All $u_i$ are integral there. The ordinary Jacobian
$$
                  J=\det(\partial u_i/\partial x_j)
$$
is nonzero and $u$ is a transcendence basis. Either $|J|_p>1$ or some $|x_j|_p>1$. Let $b$ stand for such a $J$ or $x_j$. It is algebraic over $k(u)$, so choose a polynomial
$$
        P(u,1/b)=0,\qquad P(T,0)\ne0,\qquad P\in k[T,Z].
$$
This includes the case where only a denominator of the **reference** basis is responsible for the prime. This is why one must allow $b=x_j$ as well as the [ordinary Jacobian choice](../six-next/dec26/fixed-joint.md#3-recovering-denominator-primes).

Except at primes of weight $o(H)$ the coefficients are integral and a chosen highest-degree coefficient of $P(T,0)$ is a unit. Exclude also the bounded small primes. Now $P(u,0)$ vanishes modulo $p$. Along a string of partial derivatives ending at a unit constant we find a polynomial $Q$ with $Q(u)$ divisible by $p$ and some $\partial_j Q(u)$ a unit. The former value is nonzero by independence. Replace $u_j$ by $Q(u)$ and take logarithmic differentials throughout. The resulting chart has
$$
              |J_f|_p=
               \left|J\frac{\partial_j Q(u)}{Q(u)}
                            \prod_{\ell\ne j}u_\ell^{-1}\right|_p
                         \ge p\,\|B\|_{p,0}.                      \tag{7}
$$
All the choices of $u,b,Q,j$ use a standard finite list. We may include these charts in (4) from the start. All discarded coefficient primes have the stated weight because the finitely many coefficients are in $k$.

Apply (5) at infinity, the charged primes and the exceptional and free primes. Use (6)–(7) on the rest of $S$. The extra factor $p$ cancels precisely the corresponding term in (4), giving
$$
                        \sum_v\log\|B\|_v\le N+o(H).
$$
The prime cost is shared even when many planes or pivots change there. With (3) this contradicts the common failure, since $d>0$ and every gap exceeds one. This proves the height assertion of (1) and the joint bound (2) by proof search.

## Recognizing the plane

We include the algebraic last step to separate it from the estimate about moving planes. It uses the [rank calculation](../../../../research/tensor-galois/forced-operations/Arithmetic-Scales.tex#L494-L524) and [compression by orders of the weights](../../../../research/tensor-galois/forced-operations/Arithmetic-Scales.tex#L562-L595) with arbitrary diagonal scales. We need no representation of the scales by rational parameters.

For a rational plane $U$ put
$$
       d_s(U)=\sum_v\max_{I:z_I(U)\ne0}\sum_{j\in I}\log|s_{vj}|_v ,
$$
where $z(U)$ is the transformed Plücker vector before diagonal rescaling, and take $d_s(0)=0$. We need only the finitely many places where scales are nontrivial. Take the lower convex polygon of the pairs $(\dim U,d_s(U))$. For each selected matrix and each descending row order, sum the weights coordinatewise over the places in that group. The value is unchanged. Indeed a greedy independent row list gives a maximizing basis on $U$ throughout that group, since embeddings do not change vanishing on rational planes.

Here are the details of using this description without testing the existence of rational points of general varieties.

* A maximizing row weight is a linear combination of the ranks of the prefix row systems on $U$, with nonnegative coefficients apart from the full dimension term. It is therefore submodular on subspaces. Extend to algebraic subspaces by averaging the rank formula over all conjugations of the coefficients, leaving weights unchanged. This agrees on rational subspaces. After subtracting an arbitrary slope times dimension the minimizers are closed under sum and intersection. The unique largest is Galois invariant, hence rational.
* The maximum-dimension minimizing patterns can be tested by algebraically closed field elimination on Grassmann charts. At any slope giving a unique minimizing dimension the minimizing space is unique. This computes the strict vertices and their planes. Enumerate all order groups and the finite possible rank profiles, subdividing weight and slope space by their linear comparisons. The resulting finite list of planes includes the strict vertex planes for every choice of scales. Their heights are bounded effectively by $O(a^+)$, by the [bounded algebraic calculation](../../../../research/tensor-galois/forced-operations/Arithmetic-Scales.tex#L510-L524) on these unique solutions. All degree and operation counts are bounded in terms of the input limits.

Write $c(U)$ for the log covolume of the intersection with the measured lattice in its real norm. Using primitive ordinary Plücker coordinates, it is the sum of the local log norms of the transformed wedge. Indeed a basis of the measured sublattice gives unit wedge norm at every finite place and the two exterior representatives differ by a rational scalar. Thus
$$
                         |c(U)-d_s(U)|\ll a^++h(U).
$$
At finite places one sums the absolute log sizes of the nonzero algebraic coordinates before rescaling over the bounded matrix list and all their conjugates. This costs their heights times a degree bound, even when the number of local choices is arbitrarily large.

Let $M(j)=\sum_{\ell\le j}\log\lambda_\ell$. By Minkowski's second theorem $c(U)\ge M(j)-O(1)$ in dimension $j$, and $c(E)=M(b)+O(1)$. If $U\ne E$ has dimension $b$, its last minimum is at least $\lambda_{b+1}$, so $c(U)\ge M(b)+\log R-O(1)$.

By the just-proved bound first obtain $H\le C_0 a^+$ in (1), then increase $C$ there as needed. Take the slope halfway between $\log\lambda_b$ and $\log\lambda_{b+1}$. At that slope subtract the linear function from $M$. Its value at any other dimension exceeds the value at $b$ by at least $\tfrac12\log R$. The same comparison, up to $O((1+C_0)a^+)$, holds between each strict vertex of the rank polygon and the candidate $E$. The improved bound for a different plane of dimension $b$ rules that out too. Thus the unique minimizing vertex must have dimension $b$ and plane $E$. This proves the gap theorem.

The [application to varying sets of places](varying-places.md#the-sharp-cost-of-changing-the-places) gives the uniform transverse row cover and computes the optimal universal coefficient for the prime charge.
