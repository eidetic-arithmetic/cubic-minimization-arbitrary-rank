# A rank-eleven quadratic guard for a homogeneous cubic

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [The original scale](scale.md#homogeneous-reports-and-the-scale) · [Optimization on a fixed paraboloid](paraboloid.md#the-two-verdicts) · [Checks](check_rectangular.py)

## Keeping all intermediate results in the radical

**Theorem.** For each computably enumerable $A\subseteq\mathbf N$ one can use fixed dimension and homogeneous integer forms of degrees three and two for which the following test on input $n$ is equivalent to $n\in A$.
$$
                        F=1,\qquad Q=0 .                              \tag{1}
$$
The same integral solutions result if $Q=0$ is relaxed to $Q\ge0$. Each of the following choices suffices.

* **Fixed quadric of rank eleven and signature $(1,10)$**. The cubic depends on $n$ only by adding $2y\ell_n^2$ to a fixed cubic, for a single integral linear form $\ell_n$ polynomial in $n$.
* **Fixed cubic**. The quadric has rank twelve, signature $(1,11)$ and varies in a single integral unipotent orbit. The dependence on $n$ has degree two.

In both cases the real projective cubic has no singular real point. The tested affine variety is smooth, geometrically integral and has strong approximation away from any finite place and no descent obstruction. The hard instances can be realized by [six common scores with fixed observations and target](six-scores.md#two-odd-coefficients-from-six-positions). The ranks refer to the quadratic form. There are many more variables. These statements do not assert finite fibres for the small ranks.

Use [Sun, *On Hilbert's Tenth Problem over the Integers with Few Unknowns*, v3, Theorem 1.1(ii)](https://arxiv.org/pdf/2609.01594v3#page=2). For $n\in\mathbf N$ take the fixed polynomial
$$
            n\in A\quad\Longleftrightarrow\quad
                      \exists x\in\mathbf Z^9\quad P(n,x)=0.         \tag{2}
$$
Here the signed quantifier matters. In [Sun's proof, §7](https://arxiv.org/pdf/2609.01594v3#page=16), (7.1) still requires a nonnegative last variable. Equation (7.2) instead uses a Pell square to certify positivity and shares its witness with a multiple in the Lucas certificate. The residue interpolation of Theorem 4.1 lets one impose a nonvanishing condition through a divisibility in the square combination. This is the nine-signed-variable equation used in (2). This transfer uses no uniqueness of its witnesses.

## A rectangular table

Write $X$ for the $m$ coordinates we will multiply by, $w$ for a separate vector with as many slots as needed and $Z$ for an independent integral $m$ by $\dim w$ matrix. Let $s=X^tX$. Include one slot $w_0$, a slot $w_i$ for each $X_i$, and slots for all further monomials needed down to the constant monomial indexed by zero. For a nonconstant monomial $M=X_i N$ choose one such factorization and report
$$
                         w_M-Z_{i,N}=0 .
$$
Also report $w_i-X_i=0$ for all $i$ and
$$
                     t-\sum_i Z_{i,i}=0.
$$
The last index $i$ here denotes the monomial $X_i$. Include one final homogeneous linear report $\ell(w)=0$ with the coefficients of the polynomial to be evaluated. Let $L$ collect all these reports, with **no** occurrence of $y$.

Use $m=9,X=x,E=0$ and the final report $\ell_n$ for $P(n,X)$. Alternatively use $m=10,X=(u,x)$, take $E=(u-ny)^2$ and the fixed report for $P(u,x)$. Put
$$
 \begin{aligned}
       Q&=yt-s-E,\\
       F&=y^3+2y\left(\|Z\|_F^2+(w_0-y)^2+\|L\|^2+\|r\|^2\right)
                         +2t\|w\|^2-4X^t Z w,\qquad r\in\mathbf Z^4 .
 \end{aligned}                                                       \tag{3}
$$
The whole table and all intermediate results are in the radical of $Q$. Indeed replacing $t$ by a suitable rational shear removes the terms involving $y$ in $E$, leaving a positive definite form subtracted from $yt$. In the second case use the same unipotent group $u\mapsto u-ny,\ t\mapsto t-2nu+n^2y$ as in [the scale construction](scale.md#homogeneous-reports-and-the-scale).

Multiplying by a single copy of the scale gives
$$
 y F=y^4+2\|y Z-Xw^t\|_F^2+
           2 y^2\left((w_0-y)^2+\|L\|^2+\|r\|^2\right)
           +2(Q+E)\|w\|^2.                                       \tag{4}
$$
The cost of the full product is $s\|w\|^2$, so the term $t\|w\|^2$ replaces the square of a separate height for the passive slots. At $y=0$ the value of $F$ is even. This is important since $t\|w\|^2$ by itself could take the value one there. For $Q\ge0$ and $F=1$ the inequality $y\ge y^4$ thus forces $y=1$. Then $w_0=1$, so $Q=E=0$. We have $Z=Xw^t,\ L=0,\ r=0$. Induction evaluates every monomial correctly. Conversely every signed solution of (2) gives exactly one such lift, with $t=s$.

The same construction evaluates a system of polynomials or a system linear in further unknowns $z$ with polynomial coefficients in $X$. For the latter, keep the $z$ in extra slots of $w$ and use monomials $M(X)z_j$ formed by the same recursion, starting with the free slots. Do not impose copy reports on the free $z$. Only the number $m$ of variables one multiplies **by** enters the quadratic rank. No minimality of the eleven or twelve is claimed.

## Smoothness and approximation

Differentiating in $y$ gives
$$
             F_y=y^2+2\left(\|Z\|_F^2+(w_0-2y)^2+\|L\|^2+
                                        \|r\|^2\right).
$$
At a real singularity $y=Z=r=0$ and $L=0$. Then $F_t=2\|w\|^2$ forces $w=0$. The copy and trace reports force $X=t=0$. Thus the real projective cubic is nonsingular. In characteristic zero, $F$ vanishes on the radical of $Q$. On (1) the gradient of $Q$ is therefore nonzero, and Euler's identity gives independence of the gradients on evaluating them on the radial vector.

At $y=0$ the equations become
$$
             s+E(0,X)=0,\qquad 2t\|w\|^2-4 X^t Z w=1.
$$
Over the product of this irreducible quadric cone with affine $w$-space, remove the closed set where all the coefficients of the second equation in $t,Z$ vanish. No solution lies over it. The remaining family is an affine hyperplane bundle with $r$ free. In particular it is geometrically integral. At $y\ne0$ eliminate $t$ and keep $X,w$ in the base. The quadratic part in $Z,r$ is a nonzero scalar multiple of a constant positive definite matrix of rank at least five. As in [the two fibrations](approximation.md#two-successive-fibrations), all the nonzero $y$ fibres are geometrically integral, and the first projection is generically smooth. No component lies at zero by the dimension count, so the whole intersection is geometrically integral.

The same two applications of Colliot-Thélène and Xu now give strong approximation off any one finite or complex place over any number field. The [chart and descent calculation](approximation.md#two-charts-suffice-for-the-geometric-invariants) applies unchanged with $Z$ in the base as well, by splitting the four independent $r$ squares. Its base function is nonzero by the table block. This gives geometric rationality, factoriality, trivial geometric étale fundamental group and constant Brauer group. To see points locally, put $X=w=Z=0$, $y=q^{-j}$ for $q\ge2$ and $t=c y$ with $c=0$ or $c=n^2$ according to the construction. Put $r=y R$ with
$$
                         \|R\|^2=(q^{3j}-3-2c^2)/2 .
$$
For large $j$ four squares work over $\mathbf Z[1/q]$ since the numerator is even for odd $q$. This supplies integral points locally at every prime.

Here $y=0$ is possible on real points but impossible for algebraic integral points since $2$ is not a unit. Formula (4) therefore forces $y=1$ at any integral point over a totally real number field by the norm argument. The [criterion for exactly which places can be omitted](approximation.md#exactly-which-sets-of-places-work) still holds. This last statement concerns approximation. New zeroes of $P$ in an extension can change the membership bit. For a version preserving the bit and giving finite fibres over all integral subrings of a prescribed totally real field, first use the [finite-witness circuit](real-witnesses.md#computably-enumerable-sets-and-the-fixed-cubic). Then the number of variables one multiplies by may increase.
