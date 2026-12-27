# The cross determinant throughout the integer sublevel

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The degree-21 certificate](fixed-product.md#1-the-last-height-on-the-determinant-locus) · [The six checks](check_fixed_levels.py)

**Theorem.** For nonnegative integers in the [fixed triangle](fixed-jets.md#1-exclusion-at-both-edges), the conditions
$$
                  f\le1/4,\qquad XZ=(n-1)(2n-1)
$$
give a computable upper bound on $n$.

By [the small product calculation](fixed-mixed.md#keep-the-mixed-edge) and [the degree-19 exclusion](fixed-jets.md#1-exclusion-at-both-edges), a late visit would have
$$
               2(X^2-(n-1)Z)\big(XY-(n-1/2)W\big)=X,
               \qquad f>-1/18.
$$
In the factorization $n-1=uQ, X=uP, Z=vQ, 2n-1=vP$, both $v,P$ are odd. The relation $uP^2-vQ^2=\pm1$ forces $u,Q$ to have opposite parity. Thus $n$ is odd. So is $k=36f$ by the [integer cubic formula](fixed-mixed.md#keep-the-mixed-edge). There are only six cases
$$
                           k\in\{-1,1,3,5,7,9\}.
$$

Apply [the same two local equations](fixed-product.md#2-integral-local-equations), replacing $5/8$ by $(2k+27)/72$ in $F$. The coefficient of $\sigma^3$ in the first rule of (4) is now $12(2k+27)$, and the coefficient of $\xi z_0$ in (7) is $6+(2k+27)/(3\delta)$. The second rule and the nonzero product (6) are unchanged.

For each of the six integers the [check](check_fixed_levels.py) gives twelve integer vectors annihilating all 9,222 lower coefficients. Each degree-13 leading form has the same support restriction, and their products again have rank 364 modulo 65519. Thus $\xi^9 z_0^{10}$ must tend to zero, contradicting (6). The height bound is effective by the same real elimination. $\square$

Run `leancap-run python3 -B check_fixed_levels.py`, optionally with one value of $k$. To accelerate the lift, take the graph of the modular kernel on 24 selected coordinates together with its twelve free coordinates. Lattice reduction there produces short combinations. Recover the remaining coordinates by modular arithmetic and clear any remaining denominators. The projected lattice only serves to find vectors. The checker multiplies all twelve against every original integer column over $\mathbb Z$, checks the support over $\mathbb Z[\delta]$, and tests rank in the prime field.

The result concerns the entire first cross determinant. The second cross determinant is impossible by parity at $1/4$. At lower levels its factorization has a different factor at two.
