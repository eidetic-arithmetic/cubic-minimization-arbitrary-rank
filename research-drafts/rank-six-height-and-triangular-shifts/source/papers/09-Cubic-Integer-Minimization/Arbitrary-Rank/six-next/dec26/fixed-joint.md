# The fixed triangle from joint prime counting

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Fixed objective and width](fixed-height.md#an-explicit-width) · [A general result by another route](../general/diagonal.md#1-a-uniform-statement-for-arbitrary-scales)

## 1. A bound with arbitrary algebraic shifts

Let $a=\sqrt[3]2$, $b=\sqrt[3]3$ and $p=(1,a,a^2,b,b^2,ab)$. Take fixed real algebraic $s_i$ for $1\le i\le5$, a positive rational $C$ and rational $\theta>5/13$.

**Theorem.** One can compute an upper bound for $n$ for the integral points $U=(n,U_1,\ldots,U_5)$ satisfying
$$
             n\ge1,\qquad
             |U_i-p_i n-s_i|\le C n^{-\theta}\quad(1\le i\le5).       \tag{1}
$$
In particular this gives a last-height algorithm for the full fixed triangle at $f\le1/4$. Use $s_i=-p_i c_i/6$, $c=(0,5,4,1,2,3)$, $\theta=1/2$, $C=3$ and the [width estimate for $n\ge256$](fixed-height.md#an-explicit-width). All values of the three cross determinants are allowed.

The nonclassical arithmetic input is OpenAI's joint count on products of marked lines and its logarithmic Jacobian consequence. We use the one-target obstruction and proof search from that work through these inputs. The proof does not invoke the general Vojta inequality, the effective Subspace Theorem or a conjecture on logarithms. It gives a terminating search, with no numerical estimate on its runtime or a comparison of its output to the [finite check](fixed-height.md#exact-points-through-a-million-decimal-places-in-the-height).

Here is the method. Treat all relations with coefficients of negligible logarithmic height as equations, and take the tangent plane of the tuple over that coefficient field. At a prime in the denominators of its minors, one more logarithmic derivative recovers the cost of counting the prime. Thus a single height estimate controls **both** the primitive integer minors and their contraction against the given direction. A short integral normal and the elementary degree-nine norm estimate then suffice in every dimension at least two. In dimension one there are at least nine points at infinity, which supply more than one logarithmic differential.

## 2. Arithmetic input and the role of the shift

Use the recursive theory and [proof search](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L795-L888) of OpenAI, *Vojta's conjecture and strong Bombieri–Lang*. Candidates are positive integers $M$ and failure is the existence of a solution of (1) with $n>M$. These are fixed arithmetic tests on codes, using the specified real roots. The maximum combines any finite list of candidates. Hence it suffices to rule out a common witness in any countably saturated model of that theory. In such a witness $H=\log n$ is unlimited. Work with the [external fields](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L931-L1042)
$$
 k=\{z\in{}^*\mathbb Q:h(z)=o(H)\},\qquad
 L=\{z\in{}^*\mathbb Q:h(z)=O(H)\}.
$$
Here $h$ is logarithmic height and $o(H)/H$ has zero standard part. The field $k$ is relatively algebraically closed in the internal rational field by the rational root theorem. All six coordinates lie in $L$, and $n$ is transcendental over $k$. Put $F=k(U)$ and $d=\operatorname{trdeg}_k F$.

For an integral transcendence basis $x=(x_1,\ldots,x_d)$ of $F/k$ chosen from the coordinates, and $d$ nonzero functions $f_i$ algebraic over $k(x)$, put
$$
 J_f=\frac{d\log f_1\wedge\cdots\wedge d\log f_d}
           {dx_1\wedge\cdots\wedge dx_d}.
$$
All differentials are relative to $k$. Use the following estimate for every standard finite list of such charts, dropping zero wedges. For any internal finite set $S$ of places containing infinity with $\sum_{\ell\in S,\ \ell<\infty}\log\ell=O(H)$,
$$
        \sum_{v\in S}\log\max_f |J_f|_v
                  \le \sum_{\ell\in S,\ \ell<\infty}\log\ell+o(H).    \tag{2}
$$
Evaluation uses the given embedding of $F$ in $L$ and extensions to a common finite field and to the chosen absolute values. This is [OpenAI's logarithmic Jacobian estimate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L4280-L4755), through the paragraph following *Domination at each place*. It follows there from the [joint count on marked lines](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L1223-L1257), using interpolation of changes of coordinates and local domination of algebraic charts. Integrality of $x$ means there are no further required places in $S$.

One can see the saving in the original half-power problem even before passing to Jacobians. Suppose $n$ and $r$ of the $U_i$ are algebraically independent over $k$. Mark the line of $n$ at infinity and at the $r$ points $c_i/6$. Use a three-marked line with marks $0,1,\infty$ for each
$$
           y_i=\frac{(6U_i)^3}{p_i^3(6n-c_i)^3}.
$$
The $r+1$ entries are independent over $k$. Write $g_i$ for the gcd of numerator and denominator as displayed. The left side of the joint count is
$$
           (r-1)H+\sum_i(3H-\log g_i)+O(1).
$$
The primes dividing $6n-c_i$ cost at most $rH+O(1)$ in total, counted once even though they occur on two lines. Numerator primes cost at most $rH+O(1)$. Away from 2 and 3 the remaining primes divide the reduced differences, whose product has logarithm at most $\sum_i(3H/2-\log g_i)+O(1)$ by (1). Thus $(r/2-1)H\le o(H)$. This already excludes $d\ge4$. The calculation keeps the five different shifts in the denominators. We now use (2) in all dimensions.

## 3. Recovering denominator primes

Here is an elementary use of the freedom to vary the chart at each prime in (2). Suppose $u=(u_1,\ldots,u_d)\in F^d$ has nonzero ordinary Jacobian
$$
                 B=\det\left(\frac{\partial u_i}{\partial x_j}\right).
$$
There is a fixed finite list of charts, depending on $u$, for which
$$
           \max_f |J_f|_\ell\ \ge\ \ell |B|_\ell                 \tag{3}
$$
at every good prime $\ell$ where $u$ is integral and $|B|_\ell>1$. The bad primes have total logarithmic weight $o(H)$.

Indeed, $u$ is a transcendence basis. Choose a polynomial relation $P(u,1/B)=0$ over $k$ with $P(T,0)$ nonzero. At good primes the coefficients are integral and a chosen top-degree coefficient of $P(T,0)$ is a unit. Then $P(u,0)$ vanishes modulo $\ell$. Some partial derivative of $P(T,0)$ has unit value, by taking a derivative of full degree and excluding the finitely many small primes. Hence along a chain of successive differentiations we find a polynomial $Q$ with $Q(u)$ divisible by $\ell$ and $\partial_j Q(u)$ a unit. The value $Q(u)$ is nonzero by independence. Replace $u_j$ by $Q(u)$ and take logarithmic differentials in every slot. Its Jacobian is, up to sign,
$$
                    B\frac{\partial_j Q(u)}{Q(u)}
                              \prod_{i\ne j} u_i^{-1}.
$$
Taking all possible partial derivatives and choices of $j$ gives (3). This argument uses only coefficients in $k$, so the assertion about bad primes follows by clearing the finitely many nonzero coefficients and their inverses.

## 4. The two bounds on the tangent plane

Choose $x$ to include $n$. Form the six-by-$d$ matrix of partial derivatives of $U$ with respect to $x$, and put $w$ equal to the exterior product of its columns. A coordinate of $w$ is 1. The coordinates are in $F\subset L$. Let $G$ be the primitive integral Plücker vector of the same plane, so $G=mw$ where
$$
     \log m=\sum_{\ell<\infty}\log\|w\|_\ell,\qquad
     \|w\|_\ell=\max_I |w_I|_\ell.
$$
Indeed $m$ is the least common denominator of the coordinates. Write $h=\log\|G\|_\infty$ with the sup norm.

Apply (2) with infinity and the primes at which $\|w\|_\ell>1$. Their total weight is $O(H)$ by the heights of the minors. For each nonzero minor take the tuple $u$ of the corresponding original integral coordinates. Include all the charts (3) and also the chart taking logarithmic differentials of $u$ itself. Thus at each good finite place in the set the maximum is at least $\ell\|w\|_\ell$, and at bad places it is at least $\|w\|_\ell$. It follows for any additional finite list of archimedean charts that
$$
                         m\max_f |J_f|_\infty\le\exp(o(H)).       \tag{4}
$$

For these charts take all $d$-element selections from
$$
                    n,\qquad e_i=U_i-p_i n-s_i\quad(1\le i\le5).
$$
The functions $e_i$ are nonzero since the $p_i$ are irrational and $n$ is unlimited. More explicitly, $U_i=p_i n+s_i$ would imply by comparing two conjugate embeddings that $n$ is a fixed algebraic number. In the indicated real embedding their absolute values are at most $C\exp(-\theta H)$. Their derivatives are obtained by the invertible shear of the six rows
$$
                A(v)=(v_0,v_1-p_1v_0,\ldots,v_5-p_5v_0).
$$
The minors of $(\bigwedge^d A)G$ using row 0 have magnitude at most $\exp((1-(d-1)\theta)H+o(H))$ by (4). The other minors have magnitude at most $\exp(-d\theta H+o(H))$. Since $Ap$ is the first coordinate vector, the fixed inverse shear gives
$$
          h\le(1-(d-1)\theta)H+o(H),\qquad
          \|p\wedge G\|_\infty\le\exp(-d\theta H+o(H)).          \tag{5}
$$
This uses the shifted errors themselves as functions on the tuple, with no rational-translation assumption.

For $d=6$ the first bound contradicts $h\ge0$. For $2\le d\le5$, take a nonzero integer normal $r$ to the plane with
$$
                   \log\|r\|_\infty\le h/(6-d)+O(1).
$$
Indeed the lattice of normals has Euclidean covolume $\|G\|_2$ by primitive exterior duality. Apply Minkowski in dimension $6-d$. The nine monomials $a^i b^j$ for $0\le i,j<3$ form a basis of the nonic, so $r\cdot p$ is a nonzero algebraic integer. The eight other absolute values are bounded by a constant times $\|r\|_\infty$. On the other hand contraction of $p\wedge G$ by $r$ gives $(r\cdot p)G$. Consequently
$$
        \|r\|_\infty^{-8}\ll |r\cdot p|
               \ll \|r\|_\infty\exp(-h-d\theta H+o(H)).
$$
Combining the two bounds in (5) yields
$$
       d\theta H\le\left(\frac{9}{6-d}-1\right) h+o(H)
       \le\left(\frac{9}{6-d}-1\right)(1-(d-1)\theta)H+o(H).
$$
The upper bounds on $\theta$ for $d=2,3,4,5$ are respectively $5/13,2/7,7/29,8/37$. Each is impossible.

## 5. A curve would give two independent differentials

It remains to rule out $d=1$. Take $x=n$ and let $Y$ be the smooth projective curve over $k$ with function field $F$. It is geometrically integral since $k$ is relatively algebraically closed in $F$. Write $\pi:Y\to\mathbb P^6$ for the morphism given generically by $[1:U]$ and $D$ for the reduced inverse image of the hyperplane at infinity.

The image of $\pi$ contains $[0:p]$. Indeed, for each homogeneous equation over $k$ of the image, evaluate it at $[1:U]$ and divide by the corresponding power of $n$. The value at $(0,p)$ is $O(\exp(-H+o(H)))$ by (1). A nonzero such value has magnitude at least $\exp(-o(H))$, by clearing the coefficients and taking the degree-nine norm. Hence the value is zero. The field of $p$ has degree nine over $k$ as well, since $k$ has no new elements algebraic over $\mathbb Q$ by the rational root theorem. Thus $D$ has at least nine geometric points.

By Riemann–Roch,
$$
         \dim_k H^0(Y,\Omega^1_Y(D))=g(Y)-1+\deg D\ge8 .
$$
Take two independent forms, written $j_1\,dn,j_2\,dn$, with $j_1,j_2\in F$. We show directly from (2) that
$$
                         h([j_1:j_2])\le o(H),                  \tag{6}
$$
contradicting $j_1/j_2\notin k$.

We detail the local estimates for this step. Take a finite open cover of the curve by neighborhoods with rational functions $u$ such that $d\log u$ generates $\Omega^1_Y(D)$ there. At a point of $D$ use a local parameter vanishing simply there. Elsewhere translate a local parameter by 1 and shrink to keep it a unit and $du$ nonvanishing. Include also a finite collection of such latter neighborhoods covering $Y\setminus D$, chosen disjoint from $D$. On every neighborhood write
$$
             j_i\,dn=b_i\,d\log u,\qquad b_i \text{ regular}.
$$
At every place $v$ this gives
$$
              \max_i |j_i|_v\le C_v \max_u |u'/u|_v,
              \qquad \sum_v\log C_v=o(H),\qquad C_v\ge1,        \tag{7}
$$
where the prime denotes differentiation in $n$. Here and below evaluations are at the generic point in $L$.

For clarity, embed $Y$ projectively and refine the finite cover by distinguished opens $D_+(A)$. After taking powers the homogeneous $A$ have a common degree. The functions $b_i$ on such an open are quotients of homogeneous forms by powers of $A$. At a locally normalized point the maximum of the $|A|_v$ is bounded below by an inverse coefficient bound, by identities expressing powers of every homogeneous coordinate in their ideal modulo the equations of $Y$. Use a maximizing open. This gives (7) by the heights of the finitely many coefficients, with the usual term counts at infinity. The constants are one away from a set of primes of weight $o(H)$.

At every good finite prime the reduction of the point avoids $D$. Indeed the morphism $\pi$ reduces there and its value is $[1:U]$ with all entries integral and first entry a unit. Consequently we can use one of the latter neighborhoods with $u$ a unit and the $b_i$ integral. These reduction assertions follow by spreading out the finite cover, the map and the equalities of regular functions. Equivalently one can use projective coordinates on the graph of $\pi$ and clear the finitely many coefficients in the cover and ideal identities, excluding primes of weight $o(H)$. In particular
$$
                        \max_i |j_i|_\ell\le |u'|_\ell
$$
on that neighborhood. When the left side exceeds one, (3) for this $u$ gives a logarithmic Jacobian of norm at least $\ell\max_i|j_i|_\ell$.

Use (2) with all these charts and those of (7), taking infinity and precisely the finite places where $\max_i|j_i|_\ell>1$. The sum of the finite prime weights is $O(H)$ since $j_i\in F\subset L$. The extra $\log\ell$ from (3) cancels the prime cost at good places, and (7) suffices at infinity and the bad places. We obtain
$$
        \log\max_i |j_i|_\infty+
           \sum_{\ell<\infty}\log^+\max_i |j_i|_\ell\le o(H).
$$
This implies (6) by the projective height formula, as desired. All possibilities for $d$ have now been excluded. Proof search gives the stated computable bound. $\square$
