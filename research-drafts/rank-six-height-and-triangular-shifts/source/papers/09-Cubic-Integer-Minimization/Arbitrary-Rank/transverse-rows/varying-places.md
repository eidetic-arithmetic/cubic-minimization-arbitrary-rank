# Linear approximation at an arbitrary finite set of places

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Gap estimate from joint prime counting](observed-planes.md#the-common-failure-and-its-tangent-space) · [A numerical transverse cover](2026-12-25-transverse-rows.md#input-and-output) · [Checks](check_varying_places.py)

## The sharp cost of changing the places

Let $n\ge2$. Allow a list of boundedly many $n$ by $n$ invertible algebraic matrices of bounded degree, with the identity included. The list is part of the data and can move. Write $a^+=\log 2$ plus the sum of the absolute logarithmic heights of all entries. At each of **any finite set** of rational places including infinity, choose a matrix $A_v$ from the list and an embedding giving coefficients in $\mathbf Q_v$. Use a primitive integer vector $x$, with $H=\log\max(2,\|x\|_\infty)$. Put
$$
   D(x)=\sum_{v\ \mathrm{chosen}}\log
                \frac{|\det A_v|_v}{\prod_{j=1}^n |(A_v x)_j|_v},
                  \qquad \nu=\binom n2.
$$
A zero factor gives $+\infty$. Fix any finite set $S_0$ of free primes. Count
$$
 N(x)=\sum_{\substack{p\ \mathrm{chosen},\ p\notin S_0\\
          A_p\in\operatorname{GL}_n(\mathbf Z_p)\\
          \exists j:\ (A_p x)_j\in p\mathbf Z_p}}\log p .
$$
A prime is counted only once, whatever the depth and number of contacts. Bad matrix primes are accounted for in the coefficient term.

**Theorem.** From the matrices compute a finite list of proper rational linear subspaces, independent of all local choices, the set of primes and the tolerance. Their number is bounded in terms of $n$ and the list and degree bounds, and their heights are $O(a^+)$. Outside these spaces, for any rational $\epsilon>0$,
$$
                     D(x)\le \nu N(x)+\epsilon H+C_\epsilon a^+.   \tag{1}
$$
The constants are computable from the bounds, $n,S_0$ and the tolerance alone. **The coefficient $\nu$ is best possible** even with two fixed unimodular integer matrices.

There is an inverse theorem. If outside the same list
$$
                 D(x)>(\nu-1)N(x)+\epsilon H+C a^+,              \tag{2}
$$
the entire flag of short planes constructed below is the **osculating flag of one algebraic curve** at $[x]$. More precisely, for each rational $\eta>0$ one can compute $C,B$ so that (2) implies there is a geometrically integral projective curve over $\mathbf Q$ through $[x]$, smooth there, defined by homogeneous equations of degrees at most $B$ and integral coefficient maxima at most $\exp(\eta H)$. All the successive osculating spaces have the expected dimensions there. The curve may depend on the point. For $n=2$ take the projective line.

The proof uses [OpenAI's joint count on products of marked lines](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L1223-L1257) via logarithmic Jacobians and proof search. We also give the [deduction of transverse integer rows](#transverse-rows-and-last-heights). This gives an independent route past the general Vojta inequality and explicit numerical product theorem. It still uses the underlying arithmetic of the joint count.

## Proof of the bound

Include the rational kernels of the individual algebraic rows in the exceptional list, by expansion in a number field basis. Include also the proper nonzero spaces in the [finite rank catalogue](observed-planes.md#recognizing-the-plane) for the list of matrices. Assume $x$ outside these spaces.

In the measured lattice of the [gap theorem](observed-planes.md#a-theorem-with-no-height-budget-on-the-scales), use scales $s_{\infty j}=|(A_\infty x)_j|^{-1}$ and $s_{pj}=p^{-v_p((A_p x)_j)}$ at the chosen places. Elsewhere use the identity. Thus $x$ belongs to the lattice with measured length $\sqrt n$. The full lattice in the measured real space has log covolume $D(x)$ by the determinant formula. At a chosen good prime outside $N(x)$ and $S_0$ the measurement is an isometry. In particular the charged prime sum for any short plane, or for any collection of them together, is at most $N(x)$.

The ordinary log heights of all gap planes are $O(H+a^+)$. To see this let $b_v$ bound one and the operator norms of $G_v,G_v^{-1}$, using the maximum of these three quantities. Then
$$
                       \sum_v\log b_v\ll H+a^+ .
$$
Use all nonzero algebraic evaluations of the finitely many rows at $x$ and all matrix entries and inverse entries. Sum both signs of the local logarithms over their conjugates. This avoids a constant per prime. The lattice lies between $m\mathbf Z^n$ and $m^{-1}\mathbf Z^n$ for $m=\prod_{p<\infty}b_p$. The last minimum is at most $m b_\infty$. Multiply independent short vectors by $m$ and take their ordinary wedge to prove the claim.

Set $l_j=\log\max(\sqrt n,\lambda_j)$ and $g_j=l_{j+1}-l_j$. For $g_j>0$ the corresponding gap is at least $\exp(g_j)$ and the short plane contains $x$. Thus the catalogue and the gap theorem imply, with any prescribed rational $\delta>0$,
$$
                       g_j\le N(x)+\delta H+C_\delta a^+.         \tag{3}
$$
Choose the tolerance in that theorem sufficiently small using the height estimate. By Hadamard's inequality on successive vectors and $l_1=\log\sqrt n$,
$$
        D(x)\le\sum_j l_j
          =n\log\sqrt n+\sum_{j=1}^{n-1}(n-j)g_j .                \tag{4}
$$
Now sum (3) with these weights to obtain (1).

## Why every unit of the coefficient is needed

Let $t=2^m$ and $x=(1,t,\ldots,t^{n-1})$. Use the identity at infinity and at two. At every odd prime dividing $t-1$ use the integer matrix taking this list of powers to the powers of $t-1$, with first entry one. Its determinant is one by triangularity. Take $m\ge2$. Then
$$
 D(x)=-\nu\log t+\nu\log t+\nu\log(t-1)=\nu\log(t-1),
           \qquad N(x)\le\log 2+\log(t-1).
$$
Every proper rational subspace catches only finitely many inputs, since a nonzero polynomial of bounded degree has only finitely many roots. Since $H=(n-1)\log t$, decreasing $\nu$ fails for sufficiently small positive tolerance. This needs no squarefreeness assumption.

In fact all the short planes in this example can be seen directly. Write $q=t-1$ and index rows and columns from zero. An integral basis of the measured lattice consists of
$$
                         v_k(j)=\binom jk\, t^j q^k.
$$
At two each entry is divisible by $t^j$. After the change of basis to powers of $t-1$ the $r$-th entry becomes $\binom rk t^k q^r$ by the binomial theorem. Thus all columns belong to the lattice. The absolute determinant $(tq)^\nu$ is exactly the product of the prescribed local indices. After the real scaling the columns are those of a fixed Pascal matrix multiplied by $q^k$, so $\lambda_{k+1}\asymp_n q^k$. For large $q$ the first $b$ columns span the short plane at $b$, by applying the inverse Pascal matrix to bound any later coefficient. They are scalar multiples of the first $b$ derivative columns, starting with order zero, of the rational normal curve at $t$. Thus the shared cost really can support all $n-1$ gaps together.

## When every short plane has to turn

We prove the inverse theorem. With $C$ sufficiently large depending on $\epsilon$, (2)–(4) imply, for some fixed rational $\gamma>0$,
$$
 \begin{split}
                g_j&>\gamma H+C' a^+,\\
                g_j+g_k&>N(x)+\gamma H+C' a^+\quad(j\ne k).       \tag{5}
 \end{split}
$$
Here $C'$ can be taken as large as desired by increasing $C$. Indeed isolate one copy of any one or two distinct gaps from the weighted sum in (4) and apply (3) to the remaining $\nu-1$ or $\nu-2$ copies, choosing $\nu\delta<\epsilon/2$. Thus all short planes $E_j$ are defined and $E_1=\langle x\rangle$. Write $R_j=\lambda_{j+1}/\lambda_j$. They satisfy $\log R_j\ge g_j$.

Use [the same proof search](observed-planes.md#the-common-failure-and-its-tangent-space), now for bounds $C,B$ in the statement about curves. The curve condition for given bounds is a finite algebraic test. There are only finitely many sets of equations of the indicated sizes. Geometric integrality, dimension, smoothness and the ranks and spans of successive derivatives at a smooth point are decidable by polynomial algebra. A common failure has $H$ unlimited and $a=o(H)$, since $D(x)\ll H+a^+$ by the same height estimate. Work with the external field $k$ of internal rationals of height $o(H)$, and put
$$
                         F=k(E_1,\ldots,E_{n-1}).
$$
All gap heights are $O(H)$, and none is $o(H)$. Indeed if one were, the [elementary catalogue comparison](observed-planes.md#recognizing-the-plane) would apply to it directly, by the first line of (5). This would put $x$ in an excluded plane. For this use of the comparison the slope calculation takes place in the internal model, with standard bounds on the finite rank and height calculations. Consequently each $k(E_j)$ has positive transcendence degree, by the rational root bound.

We claim $\operatorname{trdeg}_k F=1$. If it were at least two we could take two independent coordinate ratios from **distinct** planes. Indeed if two independent ratios are first found on one plane, a transcendental ratio on another plane is independent of at least one of the two. Apply the tangent calculation [(3)–(7) for the whole tuple](observed-planes.md#one-prime-for-the-whole-tuple) with a basis beginning with these two observations. Its height scale is comparable to $H$, since $E_1=\langle x\rangle$. The estimates give
$$
                       \log R_j+\log R_k\le N(x)+o(H),
$$
in contradiction with (5).

Now differentiate with respect to a transcendence basis of size one. The derivative $b_j$ of $E_j$ in $\operatorname{Hom}(E_j,V/E_j)$ is nonzero, since the field has characteristic zero and $k(E_j)$ is nonconstant. Here $V$ is the rational vector space extended to the field in use. If the composite
$$
                     E_j\xrightarrow{b_j}V/E_j\longrightarrow V/E_{j+1}
$$
is nonzero for some $j\le n-2$, its total log norm is at most $N(x)+o(H)$ by the tangent calculation again. Projection from the direct sum and passage to the further quotient are contractions at every place. However the [small dual tests](observed-planes.md#the-common-failure-and-its-tangent-space) on this Hom space now give a lower bound
$$
            \log(\lambda_{j+2}/\lambda_j)-O(1)
               =\log R_j+\log R_{j+1}-O(1).
$$
Indeed the domain has independent vectors of length at most $\lambda_j$ and the quotient by $E_{j+1}$ has minimum at least a dimensional constant times $\lambda_{j+2}$. This too contradicts (5).

Thus $E_{j+1}$ is the span of $E_j$ and the derivatives of a basis of $E_j$. This holds also for the last step $E_n=V$. Starting at the line $E_1$, induction gives
$$
                    E_j=\langle u,u',\ldots,u^{(j-1)}\rangle,
$$
where $u$ is a representative in an affine projective chart of $[x]$. In particular all planes are the osculating spaces of the projective locus of $[x]$ over $k$. To see this directly, $F/k([x])$ is finite separable, and we may take the differentiating parameter from $k([x])$. Changing such a parameter preserves the successive spans by triangularity.

That locus is a geometrically integral curve because $k$ is relatively algebraically closed in the internal rationals. Use finitely many homogeneous generators of its ideal over $k$. They have standard degrees and, after clearing denominators, coefficient heights $o(H)$. They define the required curve internally too. For precision, geometric integrality and dimension for a fixed presentation can be certified by finite polynomial calculations over the algebraic closure, which persist in the internal algebraic closure. Smoothness at $[x]$ and the osculating identities use only finitely many equations and nonzero minors at the generic point. Equivalently, evaluate the formulas for the derivatives from implicit differentiation in an étale coordinate there. All these calculations are retained under the inclusion in the internal field. Hence this curve contradicts the common failure for some standard degree bound. This concludes the proof search and proves the inverse theorem.

## Transverse rows and last heights

With infinity alone, take any fixed invertible real algebraic matrix $A$. Given rational $\delta>0$, the nonzero integer vectors $y$ with
$$
         \prod_i |(Ay)_i|\le \max(1,\|y\|_\infty)^{-\delta}
$$
are covered by a computable finite list of proper rational linear subspaces. Divide out the common integer factor, use (1) with $\epsilon=\delta/2$, and include the finitely many bounded primitive lines. Here $N=0$, and $|\det A|$ is fixed and nonzero.

In the [row cover notation](2026-12-25-transverse-rows.md#input-and-output) apply this to the integer tuple $(z_0,\ldots,z_{r-1},h)$ and the forms
$$
                      z_0,\quad h,\quad z_i-u_i z_0-w_i h
                       \qquad(1\le i<r).
$$
They are independent. For $h>0$ discard subspaces contained in $h=0$. On every remaining one choose a primitive integral equation $v\cdot z=b h$ with $v\ne0$. Every such row is transverse by rational independence of the projected direction. Taking the maximum of the finitely many row sizes gives an effective cover for every grid and every $M\ge\max(\|z\|_\infty,h)$ under the original product condition. Thus the [shifted-point cutoff](2026-12-25-transverse-rows.md#explicit-shifted-point-cutoff) applies with this alternative bound. The proof has no dependence on the numerical cover implementation.

In particular for every real algebraic ray $p=(1,p_1,\ldots,p_{r-1})$ with independent coordinates, any fixed algebraic shift $(0,s_1,\ldots,s_{r-1})$, rational $C>0$ and exponent $\theta>1/(r-1)$ rational, one can compute a last possible positive $n$ for
$$
             |U_i-p_i n-s_i|\le C n^{-\theta},\qquad U_i\in\mathbf Z.
$$
Indeed the product with $z_0=n,h=1$ is $O(n^{1-(r-1)\theta})$ and the input size is $O(n)$. Each retained equation bounds $n$ by the nonzero coefficient $v\cdot p$. This reaches the full strict range $\theta>1/5$ on the [fixed rank-six triangle](../six-next/dec26/fixed-joint.md#1-a-bound-with-arbitrary-algebraic-shifts) from the same arithmetic input. It provides no numerical comparison with the existing finite check and makes no assertion at equality.
