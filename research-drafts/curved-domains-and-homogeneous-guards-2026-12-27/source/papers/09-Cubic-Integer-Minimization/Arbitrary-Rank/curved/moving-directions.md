# How many quadratic directions must survive reduction?

**Jason Gray and Nick Etz · Eidetic Arithmetic**

27 December 2026 · Research draft with OpenAI Codex assistance in proof and exposition · [Exact checks](check_moving_directions.py)

## A finite set of fibres gives the positive tail

Take an arbitrary set of parameters $b$ and a fixed number of independent integer variables $y$. At each $b$ consider an integral quadratic polynomial
$$
                F_b(y)=y^t A_b y+L_b^t y+c_b                       \tag{1}
$$
with $A_b$ symmetric. Allow rational coefficients with a common denominator by scaling once. The fourth determinantal divisor $\delta_4(A)$ is the nonnegative gcd of **all** four-row, four-column minors, including nonprincipal minors. It is zero at rank below four.

**Theorem 1.** Suppose $A_b$ has a positive direction for every $b$ and there is a fixed positive integer $D$ with
$$
                        \delta_4(A_b)\mid D\quad\text{for all }b.       \tag{2}
$$
A finite set of parameters already gives the full image on the positive tail. In particular the positive part of the image is recursive. If every rank is at least five, this tail is eventually periodic. Thus any bounded-below family satisfying (2) has a recursive fixed image.

No effectivity, algebraicity or size bound on the variation with $b$ is needed. The conclusion concerns each fixed image. In particular one cannot infer a uniform procedure for finding the finite set. A positive lower bound on the least eigenvalue at real parameters cannot replace (2), as [the sharpness construction](#three-surviving-directions-allow-every-ce-degree) will show. Even real positive definiteness of arbitrarily high rank on every integer fibre and coercivity of the entire polynomial on the integer lattice can coexist with a complete c.e. image.

In a polynomial family a convenient sufficient test for (2) is rank at least four over **every algebraic parameter** on a variety containing the bases. Indeed the four-row minors then generate the unit ideal modulo the defining equations by the Nullstellensatz. Clearing fixed denominators supplies $D$ at all integral bases. In particular the matrices can have unbounded entries and unbounded determinant.

## Uniform local images

At any prime $p\nmid 2D$ every fibre represents every $p$-adic integer. The reduction has rank at least four. Restrict to a nonsingular ternary subspace, translate to remove the linear term and use a hyperbolic plane over the finite field to represent the required residue nonsingularly. Apply Hensel.

At each $p\mid 2D$ there is a single $k$ such that all the images on $\mathbf Z_p^m$, $m=\dim y$, are unions of residue classes modulo $p^k$. Here is a proof giving uniformity even at an anisotropic quaternary zero. Write $\mathcal A$ for the compact space of symmetric integral local matrices with a four-row minor of valuation at most $v_p(D)$. Each $A\in\mathcal A$ contains a nonsingular four-dimensional restriction over $\mathbf Q_p$. Thus it represents every nonzero $p$-adic scalar nonsingularly over the field, by isotropy in dimension five. For the anisotropic restriction apply isotropy to that form with the negative of the desired scalar appended. An isotropic restriction contains a hyperbolic plane.

There is a common $j$ such that every $A$ in this family represents the units and the units times $p$ on $p^{-j}\mathbf Z_p^m$. Indeed each solution of this problem persists on an open neighborhood of the matrix and scalar by a nonzero derivative, and the parameter space is compact. Scaling gives a common ball about zero represented by all the homogeneous forms on $\mathbf Z_p^m$. The same argument works on four-dimensional restrictions from finitely many fixed integral frames, with their determinants bounded away from zero. Such frames cover $\mathcal A$ by compactness.

At any input $y_0$, the change in the value at $y_0+h$ is
$$
                  h^t A h+(2Ay_0+L)^t h .
$$
If a linear coefficient has valuation at most $l$, one-variable Hensel gives all changes in $p^{2l+1}\mathbf Z_p$. Otherwise restrict to one of the four-frames and complete the square. For a sufficiently large **fixed** $l$, the translation is integral and its norm belongs to the common ball just obtained, by the uniform inverse bounds on the restrictions. Translation of that ball by this norm preserves it. These two cases give the claimed $k$. Equivalently one may search for $k$ by decision over the $p$-adics.

Consequently there is one modulus $M$, supported on primes dividing $2D$, such that representation at all finite places for each fibre is membership in a subset of $\mathbf Z/M$. Partition the bases according to this subset. There are finitely many parts. Within one part every target represented anywhere in the part is locally represented on **every** fibre of the part.

## The quaternary case with varying forms

In one nonempty part, if the linear term is nonzero on the rational radical of some fibre, use that fibre. Translation along an integral radical vector adds a fixed nonzero integer. The image is a union of full residue classes, exactly the locally represented set by CRT. Otherwise factor out the radical, using the primitive kernel lattice and a unimodular basis. This gives a nonsingular form of the actual rank. Complete the square, writing
$$
                   F_b(y)=s_b+Q_b(y-\nu_b).
$$
The [quadratic coset theorem and its quaternary consequence](constant-directions.md#quadratic-cosets-and-bounded-local-divisibility), from [Chan and Oh, Corollary 4.8 and Theorems 4.9 and 4.10](https://arxiv.org/pdf/1208.6060#page=15), give every sufficiently large locally represented integer on any fixed indefinite or rank-at-least-five fibre under the positive direction hypothesis. In the definite rank-four case the same conclusion holds when the valuations of $n-s_b$ at its anisotropic primes are bounded above. The fixed scaling to integral norms can be absorbed into these bounds.

It remains to treat one part consisting of positive quaternary forms after the radical is removed. The absolute determinant of each such matrix divides $D$, by invariance of the fourth determinantal divisor under integral basis changes. Hence $2D\nu_b$ is integral, $4D s_b$ is integral by the adjugate formula, and every finite anisotropic prime belongs to the fixed set $S$ of primes dividing $2D$.

If there are more than $|S|$ distinct offsets $s_b$, choose $|S|+1$ of them. At each $p\in S$ take a bound strictly above the valuations of all pairwise differences of these offsets. For a given integer $n$ at most one chosen offset per prime can exceed that bound in $v_p(n-s_b)$, including equality $n=s_b$ as valuation infinity. At least one chosen fibre therefore works for all sufficiently large compatible $n$. This proves the finite selection in this case.

### A fixed offset and arbitrarily deep local representations

For finitely many offsets treat each offset $s$ separately. Partition again according to the set of $p\in S$ where $\nu_b$ is integral locally, and choose one reference fibre in each nonempty class. All fibres in that class retain the common local image. Put
$$
                       L=4D,\qquad N=L(n-s)>0.
$$
At a finite anisotropic prime of the reference fibre where the center is not integral, $v_p(N)$ is bounded on locally represented targets by compactness and anisotropy. Let $T$ be the remaining finite anisotropic primes of that fibre. At each $p\in T$ choose $h_p>0$ so that $p^{h_p}\equiv1$ modulo the prime-to-$p$ part of $L$.

On **every** fibre in this class, representation of $N$ in these scaled coordinates implies representation of $p^{2h_p}N$ for $p\in T$. Indeed replace $y-\nu_b$ by $p^{h_p}(y-\nu_b)$. The new argument is integral at $p$ by the partition and elsewhere by the choice of exponent.

On the reference fibre, local representation at all finite places also survives division of $N$ by $p^{2h_p}$ whenever $v_p(N)$ is sufficiently high. At $p$ the vector $y-\nu$ is integral and must be divisible by $p^{h_p}$ once this valuation is high enough, by compactness away from zero and anisotropy. At every other prime the inverse scaling preserves the coset. In particular the resulting unscaled target is still an integer since it is locally integral everywhere.

Starting with a represented integer, perform these local reductions until
$$
                      N=N_0\prod_{p\in T}p^{2h_p e_p}
$$
with the valuations of $N_0$ at all reference anisotropic primes bounded. If $N_0$ is sufficiently large, the reference fibre represents it globally, and scaling back gives the target. Only finitely many positive cores $N_0$ remain. For each such core the exponent vectors giving global representation anywhere in the class form an upward closed set in $\mathbf N^T$. Choose one witnessing fibre for each of its finitely many minimal vectors by Dickson's lemma. Upward scaling in those same fibres covers the whole set. This proves finite selection.

Every individual fibre used in this proof has recursive positive tail. In the positive definite case after removal of the radical this follows just by finite search. A finite union of these sets, with finitely many exceptions, is recursive. This proves Theorem 1. $\square$

## Consequence for the one-free-coordinate construction

In the [rigid trace identity](scalar-image.md#a-rigid-range-for-the-trace-identity) take $H=\|z\|^2+h$ with $h\ge0$, or $h=0$ on the boundary. Fix the base $v,r,h$ and vary $w=(u,W)$ and $U$. After the integral shear $U\mapsto U-v^t w$ the quadratic part of $G$ on these variables is the direct sum of one square and
$$
              (3+v^tv) I + C^t C-vv^t,\qquad
              C(w)=(W_{00},L(W)).                                   \tag{3}
$$
It is positive definite at every real base. The rational matrix $C$ vanishes on the $k\ge5$ vector entries of $u$. Its rank is at least five. Indeed use $W_{00}$, the flag, equality of the two copies of the flag and the two final padding equations. The two padding rows have independent last positions. Also $C^tC$ has the same rank as $C$ by computing over the reals first.

Over any algebraic specialization of $v$, if $3+v^tv\ne0$, restriction of the first two summands to $u$ has rank at least five. At $3+v^tv=0$ the second summand alone has rank at least five. Subtracting one outer product loses at most one, and the free square supplies one. Thus the algebraic rank test above applies, with every actual rank at least five.

**Corollary 2.** On either domain the image of any fixed positive integral multiple of $G$ plus any integral terms affine in $(w,U)$ at fixed $(v,r,h)$ is eventually periodic on the positive side. This allows arbitrary restrictions on the base. Whenever the result is bounded below its fixed scalar image is recursive. In particular one cannot turn the [negative encoding](scalar-image.md#coding-with-one-remaining-square) into a bounded-below nonrecursive image by changing the price of the input or the other base coordinates. This leaves intact the nonuniform hardness of varying the objective.

## Three surviving directions allow every c.e. degree

**Theorem 3.** For every nonempty proper computably enumerable set $A\subset\mathbf N$ and every $m\ge4$, there is a fixed integral polynomial of degree six on an unrestricted integer lattice with the following properties.

* The polynomial is nonnegative over the reals and coercive on the integer lattice. Every integer fibre is finite.
* A block of $m+3$ variables has positive definite quadratic part on every integer base, with least eigenvalue at least one. Its third determinantal divisor is one.
* Its scalar image is many-one equivalent to $A$.

Here is how to force the input without multiplying by a high-degree decision polynomial. Put $a_j=2^{6j}$, $j\ge0$, and use the set of scales
$$
                \{a_j:j\in A\}\ \cup\ \{40a_j:j\ge0\} .             \tag{4}
$$
All these scales are $1$ modulo three. Take finitely many integral quadratic equations $P_i(x)=0$ on signed integers with a designated coordinate $n$ of $x$, such that the represented values of $R=3n+1$ are precisely (4), with finitely many solutions at each $n$. Use [OpenAI's single-fold theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Single-fold-Diophantine-representations-September-24-2026/build/main.tex#L41-L64) on the corresponding set of natural $n$, then four-square variables for nonnegativity and ordinary quadratic gates [as before](scalar-image.md#coding-with-one-remaining-square).

### A quadratic system that tolerates bounded errors

Add an integer $s$ and a vector $u$ the length of $x$. Use a list $J$ of quadratic residuals
$$
                  s-1-\|x\|^2,\qquad u-sx,\qquad P_i^{\rm hom}(u,s),   \tag{5}
$$
homogenizing to degree two. If $\|J\|\le B$ and $P_i(x)\ne0$ for some $i$, then $\|x\|,|s|,\|u\|$ have a computable bound depending only on $B$ and the system. Indeed on an unbounded sequence with $\|x\|\to\infty$ we have $s=1+\|x\|^2+O(B)$, $u/s=x+O(B/s)$ and hence
$$
            P_i(x)=O\big(B/s^2+(1+\|x\|)B/|s|+B^2/s^2\big)=o(1).
$$
All the integers $P_i(x)$ vanish eventually. With bounded $x$, the first two residuals give bounds on the other variables. To find a box one may use real quantifier elimination imposing $\max_i|P_i(x)|\ge1$. The use of a second vector and homogenization keeps the residuals quadratic.

### The integer polynomial

Use $w\in\mathbf Z^m$, $t\in\mathbf Z^3$ and set
$$
       F=R^2\big(1+8\|J\|^2+8\|w\|^2\big)+\|t\|^2.                   \tag{6}
$$
The quadratic block on $(t,w)$ has matrix $\operatorname{diag}(I_3,8R^2 I_m)$. On integers $R\ne0$. An upper bound on $F$ bounds $n,J,w,t$. For an incorrect original tuple the preceding estimate bounds everything effectively. For a correct tuple finiteness at fixed $n$ gives bounded $x$, then (5) bounds $s,u$. This proves coercivity and the block assertions. At a correct tuple the whole image for its scale is exactly
$$
            R^2(1+8h)+t_1^2+t_2^2+t_3^2,\quad h\in\mathbf N .         \tag{7}
$$
Take $s=1+\|x\|^2$, $u=sx$ and use four squares in $w$. Errors of the auxiliary variables cannot add further values.

**The exact targets.** We have $a_j^2\in\operatorname{im}F$ if and only if $j\in A$. Indeed $|R|\le a_j$ at that target. If $v_2(R)\le6j-2$, subtracting the first term of (6) from $a_j^2$ gives a power of four times an integer congruent to seven modulo eight. This is forbidden by the three-square theorem. The remaining possibilities are $|R|=a_j$ or $|R|=a_j/2$ when integral. Either forces $J=0$. Consequently $s=1+\|x\|^2>0$ and all $P_i(x)$ vanish. Thus the scale lies in (4), where $a_j/2$ is absent. Conversely a correct tuple at $a_j$ gives the target.

**Reading an arbitrary target.** For $N>0$ first do the bounded search for incorrect original tuples. Also check all scales $40a_j\le\sqrt N$ by (7). If there is no success, test (7) for the finitely many $a_j\le\sqrt N$, temporarily ignoring membership in $A$.

Two surviving indices $i<j$ are impossible. The first would imply $e=v_2(N)\le12i+2$ by the three-square obstruction. At the second, $12j\ge e+3$ and $N>a_j^2$ or $N=a_j^2$. Equality is impossible by the bound on $e$. Thus subtracting $a_j^2(1+8h)$ leaves valuation $e$ and the same odd part modulo eight as $N$. Representation forces the three-square test for $N$ itself to pass. But $(40a_i)^2<a_j^2$ and $v_2((40a_i)^2)=12i+6\ge e+3$. Therefore $N-(40a_i)^2$ passes the same test, contradicting the earlier check. At most one question to $A$ remains. Use fixed members and nonmembers for immediate answers, including nonpositive targets. This proves many-one equivalence. $\square$

The fourth determinantal divisor in (6) is $8R^2$. Its growth supplies the arbitrarily deep congruences used to protect the selected positive levels. The example is on the full lattice in degree six. Obtaining such an image for a **cubic on one ordinary paraboloid**, bounded below and coercive, remains open.
