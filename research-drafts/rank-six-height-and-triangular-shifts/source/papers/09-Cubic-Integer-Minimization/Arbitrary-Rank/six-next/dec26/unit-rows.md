# What changing rows built from units can achieve

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The seven tests](rows.md#4-seven-tests-for-a-shifted-triangle) · [A shifted level with no bounded norm](../general/triangle.md#1-what-persists-at-rank-six)

For the fixed shifted triangle put
$$
   a=\sqrt[3]2,\quad b=\sqrt[3]3,\quad
   p=(1,a,a^2,b,b^2,ab),\qquad
   u_i/p_i=(0,-5,-4,-1,-2,-3)_i/6.
$$
For integer rows $(r,k)$ with $r\ne0$, $\|r\|\le H$ and $|r\cdot u-k|\le1$, consider the smallest attainable $|r\cdot p|$.

* With arbitrary integer rows one can attain $O(H^{-5})$ by pigeonholing $r\cdot p$ and rounding $r\cdot u$ to the nearest integer.
* With boundedly many fixed algebraic vectors multiplied by arbitrary units of a fixed number field, the best exponent is **one**. One can attain $O(H^{-1})$ with arbitrarily small fixed shift error. Any power improvement forces the product of the norms of the distinct primes used in the multipliers to grow as a positive power of $H$, or forces growth of the coefficients. This includes simultaneous use of different fields, independently chosen powers, and cancellations.
* The [cutoff by changing integer rows](rows.md#3-from-moving-rows-to-one-late-visit) needs exponent greater than two in its power-saving form. Even the endpoint with bounded shift error costs a growing prime product. On each fixed supercritical level the same obstruction applies to tests of **every fixed polynomial degree**, with different coefficients allowed at each scale.

The general result below identifies exactly the best exponent. A trace of one balanced unit attains it. In the reverse direction one must allow a sum with unrelated factors, of heights potentially much larger than the entire answer, with cancellations at different places for different tests. We use the [numerical theorem of Alpöge, Anonymous and Claude](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src) in its [number-field normalization](../../cubic-flags/sieve-explicit.tex#L10-L46). For fixed primes and fixed coefficients one can instead use the classical number-field Subspace Theorem, giving the exponent without an effective threshold.

## 1. The exponent for a weighted system

Fix a normal number field $K\subset\mathbb C$ of degree $D$, a rational vector space $V=\mathbb Q^n$ with its integer lattice, and a proper rational subspace $C$ of outputs to ignore. Fix a basis $L_1,\ldots,L_n$ of the dual over $K$, with real algebraic entries, and rational weights $w_i$. For $H\ge2$ put
$$
    N_H(x)=\max_i H^{w_i}|L_i(x)|,\qquad
    w(v)=\max_{L_i(v)\ne0} w_i,
$$
$$
    \gamma=\min_{v\in K^n\setminus C_K}
        \frac1D\sum_{\sigma\in\operatorname{Gal}(K/\mathbb Q)} w(\sigma v).
                                                               \tag{1}
$$
The minimum is computable by linear algebra. Prescribe which of the forms $\sigma^{-1}L_i$ vanish and check that the resulting subspace is not covered by the forbidden proper subspaces. A larger normal field gives the same answer, since the tests for each pattern have coefficients in $K$ and each automorphism is repeated equally often.

**Theorem 1.** Suppose
$$
   x=\sum_{j=1}^s A_j t_j\in\mathbb Z^n\setminus C,\qquad
   A_j\in K^n,\quad t_j\in K^\times .
$$
Write $W=\max_j h(1,A_j)$ for the absolute logarithmic height bound and
$$
   \Lambda=\sum_{\mathfrak p:\ \exists j,\ v_{\mathfrak p}(t_j)\ne0}
                            \log N\mathfrak p.
$$
For any fixed $s$ and rational $\epsilon>0$ one has, effectively,
$$
          \log N_H(x)\ge (\gamma-\epsilon)\log H
                         - O_{K,L,w,s,\epsilon}(1+W+\Lambda).     \tag{2}
$$
The $A_j$, the $t_j$ and their primes may all vary. Conversely, with fixed finitely many coefficient vectors and units alone one can achieve $N_H(x)\ll H^\gamma$ for every $H$. In particular, for a fixed finite set of allowed primes and fixed coefficients, the lower and upper exponents agree when the menu includes the indicated construction.

### One unit attains the bound

Choose $v$ attaining (1) and clear its denominators. By Dirichlet's unit theorem there is a unit $t$ with
$$
      \log|\sigma t|=(\gamma-w(\sigma v))\log H+O_K(1)
$$
simultaneously. The targets sum to zero and agree at complex conjugates because the $L_i$ are real. Rounding in a logarithmic unit lattice gives the bounded error. Let $b_1,\ldots,b_D$ be an integral basis of $K$. Among
$$
               x_j=\operatorname{Tr}_{K/\mathbb Q}(b_j t v)
$$
at least one lies outside $C$, by the nondegenerate trace pairing applied to a rational functional annihilating $C$ but not $v$. Each $x_j$ is integral. Each contributing conjugate has weighted norm $O(H^\gamma)$ by construction, which proves the upper estimate.

### Eliminate cancellations before multiplying the estimates

Use $h_K=D h$ for projective heights with the unnormalized local absolute values of [the numerical theorem](../../cubic-flags/sieve-explicit.tex). Write $m_v=2$ at complex places and one elsewhere, and $S$ for the prime support counted by $\Lambda$ together with the infinite places. Discard zero $A_j$. We can reduce $s$ during the argument, keeping the remaining $t_j$ unchanged and increasing $1+W+\Lambda$ by at most a fixed factor at each step.

Fix $0<\eta<1/2$, small enough below, of the form $1/(q+1)$. At a finite place use any coordinate functional on $x$. At each infinite place choose a representative embedding $\sigma$. Use either a coordinate functional or any $L_i$ on the output in this embedding. Since $x$ is rational the latter reading is $L_i(x)$ if the row before embedding is $\sigma^{-1}L_i$. Thus the induced rows on the $s$ inputs $t_j$ lie in a list of bounded length and height $O(1+W)$.

Suppose $s\ge2$. At each $v\in S$ leave the coordinate basis on the $t_j$ unchanged, or replace one coordinate $j(v)$ by one such reading $F_v$ whose coefficient there is nonzero. Denote by $P$ the product
$$
       P=\prod_{v\ {\rm with\ replacement}}
             \left(\frac{|F_v(t)|_v}{|t_{j(v)}|_v}\right)^{m_v}.
$$
The normalized product in the numerical theorem is exactly $P\exp(-s h_K(t))$, because the $t_j$ are units off $S$. If $P\le\exp(-\eta h_K(t))$, that theorem gives one of two reductions.

* If $h_K(t)\ll1+W+\Lambda$, replace one $t_i$ by $(t_i/t_j)t_j$ for another index $j$. The height of the ratio is bounded by $h(t)$.
* Otherwise use the given nonzero equation $y\cdot t=0$, with $h(y)\ll1+W$, to eliminate any one term with nonzero coefficient.

Both substitutions have the asserted cost by the height inequalities for products and sums. They preserve $x$ and reduce the number of terms. Thus after finitely many reductions either $s=1$ or **every** permitted choice of replacements gives $P>\exp(-\eta h_K(t))$. For fixed primes and fixed coefficients the classical Subspace Theorem gives the same reduction off bounded projective height, by eliminating with an equation for one of its finitely many exceptional subspaces.

Assume $s\ge2$ at this final step. At every place omit a coordinate of largest modulus, replacing it by an output coordinate where its coefficient is nonzero. The output is integral. Hence
$$
      (1-\eta) h_K(t)\le D\log\max(1,\|x\|_\infty).
                                                               \tag{3}
$$
This controls even inputs whose heights were originally unrestricted.

Choose one $A_j$ outside $C_K$. Omit its coordinate at every place. At a finite place use any output coordinate with nonzero coefficient there. At an infinite place with embedding $\sigma$ use $L_i$ attaining $w(\sigma A_j)$. The denominators in $P$ multiply to one. Integrality at finite places and the definition of $N_H$ at infinity give
$$
     \exp(-\eta h_K(t)) < P
                  \le N_H(x)^D H^{-D\gamma}.                    \tag{4}
$$
For $s=1$ the same upper estimate holds, and the lower estimate is $P\ge\exp(-O(1+W+\Lambda))$. Indeed the ratios are now nonzero coefficients from a bounded list of height $O(1+W)$ after the reductions. Sum their negative local logs by the height of each reciprocal.

It remains to treat $N_H(x)\le H^\gamma$. Inverting the fixed system gives $\log\max(1,\|x\|_\infty)\le (\gamma-\min_i w_i)\log H+O(1)$. Choose $\eta$ so that $\eta(\gamma-\min_i w_i)/(1-\eta)<\epsilon$. Equations (3) and (4), or the one-term estimate, give (2). $\square$

A uniform corollary concerns integer rows whose coordinates themselves have few prime factors. Use the nonzero coordinates as the $t_j$ with standard basis vectors. In (2) one may take $W=O(1)$ and $\Lambda\le D\log\operatorname{rad}(\prod_{x_i\ne0}|x_i|)$. Any fixed power improvement on (1) therefore costs a power of $H$ in this radical.

## 2. The sharp exponent for the fixed triangle

Use the seven forms on $(r,k)$
$$
        r\cdot p,\qquad r\cdot u-k,\qquad r_i\quad(1\le i\le5)
$$
with weights $\alpha,\beta,-1$ respectively, where $\alpha\ge\beta\ge-1$. Ignore vectors with $r=0$. For one nonconstant vector let $P$ be the fraction of conjugates with nonzero first reading, $D_0$ the fraction with first zero and second nonzero, and $Z$ the fraction with both zero.

**Proposition 2.** Here
$$
        P\ge1/3,\qquad Z\le1/3,\qquad
        \gamma=(\alpha+\beta-1)/3.
$$

Apply inverse automorphisms to the readings. The nine conjugate pairs of rows occur equally often by independence of the cube classes. Absorb the six $p_i$ into the unknown coefficients. The rows become
$$
    (1,z,z^2,w,w^2,zw,0),\quad
    (0,-5z,-4z^2,-w,-2w^2,-3zw,-6)
                  \qquad (z^3=w^3=1),
$$
with the second multiplied by six. Every seven first rows have rank six. Every four pairs have rank seven. The [finite check](check_unit_rows.py) gives a short certificate by reduction modulo seven, sending the primitive cube root to two. It checks all $36$ sets of seven marks and all $126$ sets of four. Nonzero minors over the residue field remain nonzero in characteristic zero. This proves both inequalities.

For equality take the affine reading
$$
       h+x/a+z'/a^2+(5\omega+4\omega^2)/6,
$$
where $h,x,z'$ denote the first three actual entries and $\omega$ is a primitive cube root of unity. Its leading reading is nonzero precisely on $z=1$. Of the two remaining slices only $z=\omega$ also kills the offset. Thus all three fractions equal $1/3$. Minimizing $\alpha P+\beta D_0-Z$ now gives the formula.

With $\alpha=1,\beta=0$ the trace construction affords $\|r\|\ll H$, $|r\cdot p|\ll H^{-1}$ and bounded shift error. For arbitrarily small prescribed constant shift error, decrease the target logarithms by a large fixed constant on the offset-only embeddings, increasing them by the same constant on the leading embeddings. Then rescale $H$ by a fixed constant to arrange $\|r\|\le H$, using $r_0=r\cdot p-\sum_{i>0}p_i r_i$. The first bound changes by a constant factor. With $\alpha=1+\nu$, $\beta=0$, any $\nu>0$ rational, (2) with $\epsilon=\nu/6$ shows that achieving
$$
      \|r\|\le H,\qquad |r\cdot p|\le H^{-1-\nu},\qquad
                        |r\cdot u-k|\le1
$$
forces $1+W+\Lambda\gg_\nu\log H$. This proves the sharpness assertion, including the growing prime product at the exponent-two endpoint.

In particular no fixed finite list of integer linear recurrences with constant rational coefficients produces even **one** such row at arbitrarily large scales if the indices used are $H^{o(1)}$. Indeed, past the finite transient, their terms are sums of fixed root powers times polynomial coefficients in the indices. The latter cost $o(\log H)$ in height. The same argument works for a bounded number of products and sums of such terms. Pure powers require no bound at all on their exponents.

## 3. Arbitrary polynomial degree on the shifted level

Use the setting of [the shifted nonic theorem](../general/triangle.md#1-what-persists-at-rank-six), with any allowed radicands and lower terms, no rational point on the stationary line, and a fixed rational level $l>f(u_*)$. Fix a positive degree bound $m$. Take the rational space of polynomials of degree at most $m$ modulo $f-l$, keeping the constants. Choose a rational basis starting with one and clear a fixed denominator so that integer polynomials have integral coordinate vectors. Use $C$ for the space of constants. On the level use the real branches near
$$
    X=t p+u_*+t^{-1/2}Y,\qquad t=s H^2,\qquad 1\le s\le2,
$$
over a fixed relatively open patch of the limiting transverse ellipsoid, with compact closure inside a regular coordinate chart. A small box in the free chart coordinates suffices. Write $\|G\|_H$ for the supremum of the absolute value of a polynomial on those branches over the indicated scales.

**Corollary 3.** There is a computable $\gamma_m>0$ such that (2) and its matching trace construction hold with $N_H$ replaced by $\|G\|_H$ and $\gamma$ by $\gamma_m$. In particular, any varying nonconstant integral polynomial of bounded degree and uniformly bounded value on these patches costs $1+W+\Lambda\gg\log H$ in every representation of fixed length. This applies also to a representation of its original coefficient list before reducing modulo the level. All constants for the patch are effective given a rational inner box and a compact chart with effective data.

**Proof.** Put $r=t^{-1/2}$ temporarily. The transverse equation is
$$
       q(Y)+f(u_*+rY)=l
$$
in a fixed transversal, with $q$ positive definite. Solve for one coordinate analytically in $r$ near zero, using the same chart across a compact patch. For a polynomial $G$ set $w(G)$ equal to the highest exponent of $r^{-1}$ with nonzero coefficient function on the patch. The Laurent series starts no higher than $2m$ and its coefficients are linear in $G$. The Taylor coefficients of the solved coordinate are rational functions on the limiting quadric over real algebraic coefficients by implicit differentiation. Vanishing on the open patch is identical vanishing there as a rational function, by irreducibility and the smooth real points. Thus the successive kernels are computable linear subspaces over a fixed real algebraic field.

Their intersection is zero in the chosen space. Vanishing to every order would give vanishing on an open subset of the smooth real level, hence on the entire absolutely irreducible level. In particular the computation stopping at zero terminates. Choose a real algebraic basis $G_i$ adapted to these kernels with weights $w_i=w(G_i)$, and dual rows $L_i$. For each weight the leading coefficient functions $g_i$ are independent by construction. Uniformly on the compact patch,
$$
      H^{-w_i}G_i(X) = s^{w_i/2}g_i(Y_0)+O(H^{-1}),
$$
where $Y_0$ denotes the limiting point in the same chart. The functions on the right are independent across different weights as well, by the powers of $s$. Evaluation at finitely many algebraic sample points in the patch and scale interval therefore gives an invertible limiting matrix. One can find such points by enumeration. Uniform boundedness above follows from the same expansion. Consequently
$$
     \|G\|_H\asymp \max_i H^{w_i}|L_i(G)|
$$
for all coefficient vectors, uniformly for large $H$. The interval in $s$ is important for this assertion.

Take a normal field containing the rows. The weight of each nonzero algebraic polynomial is exactly its weight in (1). If a nonconstant polynomial had nonpositive sum of conjugate weights, its conjugate product would be bounded on the end patch, contrary to [the norm obstruction](../general/triangle.md#5-why-only-the-cost-remains). Thus the computable minimum in (1) is strictly positive. In fact $\gamma_m\ge1/9$ for every $m$. The kernel tests in the Laurent expansion are defined over $\mathbb Q(a,b)$ when $u_*$ is chosen with first entry zero. Indeed stationarity is a nonsingular linear system there and the conditions of identical vanishing are rational function identities on the limiting quadric. Thus the conjugate weight test for $\sigma G$ is determined by the restriction of $\sigma^{-1}$ to that degree-nine field. Each of the nine restrictions occurs equally often, so any positive average of the integer weights is at least $1/9$. Applying Theorem 1 proves the corollary, since rational reduction of coefficients only changes their heights by a fixed additive constant. $\square$

For the [many-pair family](triple.md#1-a-neutral-end-with-three-representations), with pairwise distinct coefficient pairs, the same deduction works through degree two by the [quadratic norm theorem](quadratic.md#1-the-norm-theorem). Here a nonzero polynomial of degree at most two cannot vanish on an entire patch, by the same norm theorem. On the full real tube in either problem take an open ball in the transverse variables. No implicit function is then needed. In the triangle one must in that case ignore the entire subspace of polynomials in the objective, by the [full-tube classification](../general/triangle.md#1-what-persists-at-rank-six).

This concerns a test small on an open patch for each scale. An identity valid only at the actual integer point, or division by a modulus found from that point, has no such requirement. The [two cubic residuals](residue.md#2-the-fixed-example) retain precisely this additional possibility.
