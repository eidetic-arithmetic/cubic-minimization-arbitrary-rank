# Adversarial audit of the one-square threshold

**Jason Gray and Nick Etz · Eidetic Arithmetic · 27 December 2026**

Proof reconstruction and arithmetic checks with OpenAI Codex assistance. The sources checked at [4df3b3ca8](https://github.com/Jason1649/Math/tree/4df3b3ca8db77d602ca532a92c9dde8a285ef1c6) are [one-square.md](one-square.md) and [two-guard.md](../../../10-Signed-Cubic-Equations/gram/two-guard.md). The [standalone paper](One-or-Two-Squares.tex) at [ac3243fd5](https://github.com/Jason1649/Math/commit/ac3243fd5dc6f02d52326fe84790f9122f26e7c2) gives a second construction for the hard direction. The similar title in the seven-variable signed cubic program is a different problem.

**Verdict.** Both original proofs survive. In particular the proof of coercivity in the negative case uses a growing sublevel cutoff. Merely excluding negative values would leave a real gap. The new argument gives a polynomial right inverse and proves the least escape degree for the new family. No claim of a referee report, formal verification, or exhaustive priority search is intended.

## 1. What is quantified

The decision procedure takes arbitrary finite dimension and rational data, with no additional linear faces. Its rank is computed on the convex constraint. The hardness theorem first fixes a computably enumerable set, then the dimension, cubic and two forms. The input is the integer in the square. It suffices to take one complete set. The equality version is optimization on the quadratic boundary. It does not decide arbitrary cubic equations with one additional equation.

Completeness of unboundedness in the displayed family follows from the equivalence with the chosen complete set. An independent enumeration in this family is to search for a point with value below zero. For arbitrary cubics, finding such a point does not certify unboundedness. The complement in the family is co-c.e.-complete. The origin always gives zero, so the hard zero test concerns the shifted cubic $F_n+1$.

## 2. Attacks on the algorithm

### Changing nullspaces and lost congruence classes

The polynomial Gram argument needs eventual semidefiniteness only on integer parameters. Minor signs on the positive real tail agree with their eventual signs on integers. For an identically null polynomial vector, positivity then gives a polynomial kernel vector. The degree cancellation uses a relation in one parity block, hence genuine polynomial powers. The replaced column has a nonzero constant coefficient on itself. The argument would fail for a basis merely invertible over the field of rational functions.

Clearing denominators creates a finite index lattice. At parameter $j$ the columns $(1,0),(-j,2)$ lose half the lattice. On $(2x+jy-1)^2$ they give the wrong minimum at every odd $j$. The adjugate covers all cosets using a fixed list, even when the set of duplicate representatives varies with $j$. A common kernel coefficient can then be discarded only if identically zero, with isolated exceptional fibres inspected separately.

### Rounding order and the floor convention

On $(z-jy)^2+j^2(y-1/3)^2$ the real centre has $z=j/3$, whereas the integer optimum has $y=z=0$ for every positive $j$. Rounding the low-degree coordinate first within a fixed window fails. In the reduced basis the uniform comparison of forms bounds only the distances of the largest degree coordinates at the first step. The recursion recomputes the conditional centre after fixing them. For $j/2-1/(j+2)$ the floor on even $j$ is $j/2-1$. Omitting the sign of the proper remainder gives the wrong branch infinitely often.

### The epigraph really needs a proof

For $(2v-t)^2$ above $t\ge x^2$ the boundary fails to minimize over heights at every odd $x$. A shear holding a free coordinate fixed is legitimate only after fixing the correct residue of $t$. Each such class has an admissible least height for every $x$. That height is a polynomial after further progression splitting. A general rational boundary first requires checking the progressions on which equality is possible.

For the free matrix $tA+B(x)$, semidefiniteness at a lower endpoint and $A\succeq0$ are necessary and sufficient on the whole base. On $\ker A$ the affine block must be constant by both signs of $x$. Its kernel is a common kernel by positivity, whereas a kernel occurring only at $t=s(x)$ need not persist. The case split on the cubic coefficient must follow the $w$ shear. With zero coefficient the next shear works because the $t^2$ coefficient after minimizing in $u$ is affine minus a nonnegative square. Failure of negativity everywhere forces that square to be constant. In the marginal case $\rho=-b_0\sigma$ with $b_0>0$ the derivative still gains $b_0\sigma x^2$ to leading order.

For positive cubic coefficient the decisive point is uniformity in **both** the height and the unbounded free coordinates. With $V=v/t$ and $R=\|V_w\|$, minimizing only $u$ gives $\|V_u\|\le C(1+|x|)(1+R)$. Then $|q+2r^tV|/(st)=O((1+R)/|x|)$ and $|(s+t)c|/(s^2t^2)=O(|x|^{-3})$. Completing a scalar square costs at most $K/|x|+K^2/(4\lambda x^2)$ in the normalized comparison. No uniform bound on $R$ was used. For example the matrix with rows $(t,x),(x,1)$ is singular at the endpoint. Inverting that full matrix would invalidate the comparison.

Rounding independently to the endpoint translate bounds the **expected** quadratic increase by a quarter of the trace. No bound for deterministic rounding of a large linear term is implicit here. The endpoint minimum bounds the expectation below. In clearing the positive multiplier $t^2/s^2$ compare the inner expression with $\max(0,m_0)$ to cover a negative endpoint optimum. For all remaining tails and fixed fibres the finite arithmetic is effective. Shifting the start of a progression and clearing denominators in its step gives a path feasible from index zero.

## 3. The original rank-two proof, independent of the replacement

The notation in this section is that of [two-guard.md, equations (4)–(13)](../../../10-Signed-Cubic-Equations/gram/two-guard.md#reading-a-tuple-from-two-integers). In particular the original negative term is $-M$. The new paper uses $-X$.

**First potential circularity.** One cannot assume $X=(M^2+1)\xi$ to make the digit table exact. On $M\ge1,F_n\le M$, take $m=M^2+1$, $b=\sqrt M/64$ and $e=X-m\xi$. The available error is at most $\sqrt{2M}/128<b$. The two first-index reports give
$$
 |m w_{i+1}-X w_i|\le (2M+3)b\le5Mb.
$$
On the constant row the first edge bounds $e$ without any decoding. Given the already correct row through $i$, the preceding edge bounds $|e\xi^{i-1}|$ by $5Mb$. The next difference from a true power, multiplied by $m$, is therefore bounded by $5Mb(1+\sqrt{2M})$. Dividing by $M^2$ gives at most $5(1+\sqrt2)/64<1$. This is strict even at $M=1$. Induction gives the powers through the required edge at $3J$.

**Second potential circularity.** Only now may the cost of $M-w_{2J,0,1}$ be read as a cost of $M-\xi^{2J}$. It gives $\xi^{2J}\ge(1-1/\sqrt2)M>M/4$. Thus $|\xi|^{3J}>M^{3/2}/8$ while $|e\xi^{3J}|\le5M^{3/2}/64$. The integer $e$ is zero. Every first-index step is exact. The $J$-shifted copies of all second-index steps have error at most $2b<|\xi|^J$, forcing the unshifted integer differences to be zero. The shifted code, quotient, polynomial and input reports work for the same reason. Some auxiliary columns may remain wrong by one. Their exactness is unnecessary.

**No hidden assumption about products.** After expansion the right side of each digit equation uses only strictly earlier digit indices, with total degree at most $D$. The outer induction is on the last nonzero index. The inner induction is on total degree. The reduction modulo $\xi^2$ alone would be insufficient for high powers. Instead compare with a product of two bounded slots already known at the previous step. Its discrepancy is strictly below $|\xi|/4+\xi^2/16<\xi^2$. This also handles signed digits and $|\xi|=1$. The extra factor of $\xi$ on the polynomial report handles a nonzero constant at the origin.

**Growth and sign.** On a true fixed tuple, $M\sim \xi^{2J}$. The squared quotient costs are $O_a(\xi^{4(d-1)D})$, the squared offset costs are $O_a(\xi^{4(d-1)})$, and scaled slot costs are $O_a(\xi^{2J-2})$. All are lower order by $J=2dD+2$. Thus the unpadded values tend to minus infinity. Four independent squares supply each missing nonnegative difference. On a negative instance the strict bound $F_n>M$ for every $M>0$ and $F_n\ge-M$ for $M<0$ bound $M$ on every sublevel. The constant row then bounds $X$ and the slack, the unshifted second-index rows control the starts, and $m\ge1$ controls the first-index recurrences even at $M=0$. The zero case forces the origin. For the passive Hessian use zero in the literal constant slot and drop all affine offsets. The nullspace then vanishes in the same order at every fixed feasible real base. This proves pointwise definiteness without asserting a uniform eigenvalue bound.

## 4. Stress points in the alternative construction

The [new proof](One-or-Two-Squares.tex#L204) uses a circuit of $d$ signed slots and its $d^2$ products. The first row fixes the size of $M$ using approximate identities alone. The duplicated Horner steps give exact integer identities because $(X+4)B<X^d/2<M$ for $X\ge1$, $d\ge2$ and $B=\sqrt{2X}/(32(d+1))$. One must still check the row ends. The two terms $p_{\ell_{b_i}}$ and $U_{h_{i,0}}$ do this by comparing $M(X b_i)$ with $Xh_{i,0}$. Product recovery by repeated reduction uses only $B^2+B<X$. At $X=0$ uniqueness is a separate zero-energy argument.

An unscaled input square would be fatal. A true tuple for another input would incur just a constant charge along the whole curve, so $-X$ would still win. The scaled input square costs $K^2 X^2$ for an input off by one. Conversely an error of one in $W_1$ is allowed on arbitrarily low sublevels of a positive instance. These are different tests.

The right inverse takes $X=C(a)-y$ and works even when $X$ is zero or negative. The last Horner entry $h_{0,0}$ equals $M$ of degree $d$, so its $W$ component has degree $3d$, not $3d-1$. The same asymptotic follows with errors $O(\sqrt X)$ before integrality is used. It rules out any lower-degree real polynomial escape. The degree depends on this presentation of the Diophantine circuit. It is not a minimal degree across possible encodings.

## 5. Reproduction and scope

Run the linked Python scripts individually with Python 3.10 or newer. The first three need only the standard library.

| Script | Reproduced checks |
| --- | --- |
| [Rank one](check_one_square.py) | 2,268 scalar minima, 1,080 coset cases, 1,600 rescalings, 16,665 vertical comparisons |
| [Original rank two](../../../10-Signed-Cubic-Equations/gram/check_two_guard.py) | 24,770 expanded reports, 85,280 bounded products, 7,000 ratio steps and five complete tables |
| [Independent regressions](check_square_boundary.py) | 246 singular endpoint comparisons, 20,511 error bounds and perturbations, 126 right-inverse evaluations in three circuit sizes |
| [Related certificate checks](check_small_certificates.py) | 15 basis trials, 31,250 chain checks, 24,942 penalty checks, 11 Pell cases and 87,846 lifts, with SymPy |

The checks are finite and supplement the proofs. The stronger bit-complexity classification in [small-certificates.md](small-certificates.md) is a separate result and is not needed here. The later [two-free.md](two-free.md) controls the number of free directions while allowing many squared coordinates. Neither a small free dimension nor a small total dimension follows from the rank threshold alone.

For comparison, the Euclidean polynomial-lattice result of [Bogart, Goodrick and Woods, Theorem 1.3](https://arxiv.org/abs/1909.04762) has rational-function targets. An arbitrary polynomial Gram form may have odd degree. The [polyhedral result of Ari, Del Pia and Hildebrand](https://arxiv.org/abs/2612.15838) concerns rational polyhedra in fixed dimension. [Jeroslow](https://doi.org/10.1287/opre.21.1.221) permits a system of quadratic constraints. No matching theorem was identified in these comparisons. The priority claim should remain limited to the comparisons actually made.

