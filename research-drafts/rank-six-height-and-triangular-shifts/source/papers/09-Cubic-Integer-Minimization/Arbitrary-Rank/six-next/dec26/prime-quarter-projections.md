# Rational projections in the quarter-range prime tail

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Prime-tail theorem](prime-quarter.md#the-range-for-an-algebraic-ray) · [All-grid projection bound](grid.md#finding-the-projection-and-proving-the-upper-bound)

## The bounds and the obstruction

Keep the hypotheses of the [quarter-range theorem](prime-quarter.md#the-range-for-an-algebraic-ray). Put $e_j=(j-1)\beta-1$, $e=e_n$, and let $d$ be the largest dimension of the rational spaces
$$
W_\lambda=\{r\in\mathbb Q^n:r\cdot(a-\lambda p)\in\mathbb Q\}.
$$
We have $1\le d<n$. Write $h=n-d$ and define
$$
u_{\rm proj}=\begin{cases}h(1+\beta)/e_d & e_d>0,\\ +\infty & e_d\le0.\end{cases}
$$

**Theorem.** The prime-tail formula holds for every fixed $0<\delta<\kappa$ with
$$
e\kappa<\min\{1/4,u_{\rm proj}\}.
$$

A bound involving the rational projection is necessary in general. Take $n=8$, $\beta=4$, $p=(1,\alpha,\ldots,\alpha^7)$, and $a=(0,\ldots,0,\alpha)$ for a real algebraic $\alpha$ of degree eight. A rational point would have rational first coordinate $T$, and rational second coordinate $T\alpha$ would force $T=0$. The resulting point $a$ is irrational. Here $W_0$ has dimension seven and its projection to the first seven coordinates gives the all-grid upper bound $M^{7/23+o(1)}$. Since $e=27$, any $e\kappa\in(5/23,1/4)$ places $R M^\kappa$ strictly above this upper bound. At $\tau=M^\kappa$ the prime-tail probability is then zero. The projected cutoff in this example is $u_{\rm proj}=5/23$, and the theorem reaches every fixed power below it.

## The exact scale on a rational graph

Choose $\kappa_1>\kappa$ satisfying the same strict bounds and use the [dual notation](prime-quarter.md#many-directions-at-the-same-denominator) with $\rho\le M^{\kappa_1}$. Put $U=\log_M D$, so $0\le U\le e\kappa_1$. On a graph of rational dimension $j$, the independent scales have product
$$
H E^{j-1}=M^{[(n-j)(1+\beta)-e_j U]/e}.
$$
Its exponent divided by $j$ decreases with $j$ because $H/E>1$. On a fixed maximal graph its value is
$$
g=\frac{h(1+\beta)-e_d U}{de}.
$$
For a rational subspace with both leading forms independent the scale product is at least $M^{1-U-z}$. Descent through the finite rational exceptions, as in the [two-scale product proof](prime-grid.md#2-avoiding-rationals-as-well-as-integers), gives
$$
\lambda_1(\Lambda_z)\ge M^{\min\{g,(1-U-z)/(n+1)\}-o(1)}.         \tag{1}
$$
When $g\ge U/n$, (1) implies $\lambda_1(\Lambda_z)\ge M^{U/n-z/(n+1)-o(1)}$ since $U<1/4$. In the [multiplicity estimate](prime-quarter.md#many-directions-at-the-same-denominator) the two packing bounds are then $M^{jU/n+O_n(\eta)+o(1)}$ and $P M^{-jU/n+O_n(\eta)+o(1)}$. Their geometric mean gives the required square-root bound. This alone proves the improved sufficient range
$$
e\kappa<\min\left\{\frac14,\frac{nh(1+\beta)}{de+n\max(e_d,0)}\right\}
$$
by ensuring $g>U/n$ throughout the chosen range.

## Quotient by the maximal graph

Below the projected cutoff, $g$ stays positive by a fixed margin. Suppose $g<U/n$. Fix a maximal rational graph $B\subset\mathbb Q^{n+1}$, the rational kernel of $J=k+r\cdot a-\lambda(r\cdot p)$. The quotient $\mathbb Q^{n+1}/B$ has dimension $h+1$, and $J$ is nonzero on every nonzero rational vector of the quotient.

In the scaled coordinates of $\Lambda_z$, subtract $\lambda M^{1-z}/H$ times the second coordinate from the first to obtain $M^{1-z}J$. Retain $r\cdot p$ and $d-1$ of the transverse forms as an independent system on $B$. Subtract fixed linear combinations of those forms from the other $h$ transverse forms so the latter vanish on $B$. These changes in scaled coordinates and their inverses have bounded operator norms, since $M^{1-z}/H$ and $E/H$ are bounded. Thus the Euclidean quotient norm is comparable to the norm from $M^{1-z}J$ and those $h$ forms scaled by $E$. The restriction to $B$ has scales $H,E,\ldots,E$.

Apply the same product argument on the graph and on the quotient lattice. In the quotient one can retain $J$ on every rational subspace, and in the graph one can retain $r\cdot p$. The average exponent of the scale product in each decreases with the dimension. Consequently the graph and quotient first minima are at least $M^{g-o(1)}$ and $M^{a_z-o(1)}$, respectively, where
$$
a_z=\frac{\log_M(M^{1-z}E^h)}{h+1}
    =\frac{1-U-dg-z}{h+1}.
$$

Fix a denominator $q$ in one group $Q\le q<2Q$, $P\le\max(q,Y)<2P$, and take $z=\log_M(P/Q)$. Let $V$ be the span of its short lifted vectors in the lattice allowing $k\in q^{-1}\mathbb Z$. Write $j=\dim V$, $t=\dim(V\cap B)$, with $B$ identified with its scaled real image, and $\ell=j-t$. There are no nonzero short lifted vectors in $B$. In fact $k$ is a fixed rational linear function of $r$ on $B$, so allowing $k\in q^{-1}\mathbb Z$ with $r$ integral enlarges the graph lattice by only a bounded index. Its first minimum still exceeds the ball radius $O(M^\eta)$ for $\eta$ small. Hence $1\le\ell\le h+1$.

The covolume of $V\cap\Lambda_z$ factors into that of its intersection with $B$ and that of its orthogonal projection to the quotient. The two first-minimum bounds give a lower bound $M^{tg+\ell a_z-o(1)}$ for this product. The larger lattice in $V$ has index at most $q$. Since its short vectors span $V$, the [volume packing bound](prime-quarter.md#many-directions-at-the-same-denominator) gives at most
$$
P M^{-tg-\ell a_0-z(1-\ell/(h+1))+O_n(\eta)+o(1)}
$$
short vectors. The $z$ term can be dropped.

Use the graph decomposition also for the first packing bound, in $\Gamma_\rho^*$. Write $E=M^{-s}$ and let $B'$ be the $r$-projection of $B$. In $\Gamma_\rho^*$, the restriction to $B'$ still has first minimum at least $M^{g-o(1)}$. The quotient has first minimum $\gg E$, since its coordinates are the same $h$ fixed transverse forms scaled by $E$ and they give an invertible coordinate system on the rational quotient lattice. The projected span of $V$ in $\Gamma_\rho^*$ meets $B'$ in dimension at least $t$, since the projection is injective on $B$. Its image modulo $B'$ has dimension at most $\ell$. Factoring the projected covolume gives a lower bound $M^{tg-\ell s-o(1)}$. Its short vectors span the projected space, and the projection is injective on the set of modes counted. Combining volume packing with the first minimum of the entire $\Gamma_\rho^*$ gives at most
$$
M^{\min\{jU/n,\,\ell s-tg\}+O_n(\eta)+o(1)}
$$
short vectors.

It suffices that $\min\{jU/n,\ell s-tg\}\le tg+\ell a_0$. Put $x=U/n$ and $w=g/x\in(0,1)$. We have $hs=U+dg$ and $a_0=(1-hs)/(h+1)>x$ since $U<1/4$ and $g<x$. If both bounds in the minimum exceed $tg+\ell a_0$, they force
$$
\frac{a_0-x}{x-g}<\frac{t}{\ell}<\frac{s-a_0}{2g}.
$$
The endpoints are in reverse order provided $(1+w)a_0\ge(1-w)s+2wx$. On substituting $hs=x(n+dw)$, this is
$$
1+w\ge x\left[(n+dw)\left(2+\frac{1-w}{h}\right)+2w(h+1)\right].
$$
At $x=1/(4n)$, the left side minus the right side, multiplied by $4n$, is
$$
2n-\frac nh+(2n-1)w+\frac dh w^2>0.
$$
It is greater still for $x<1/(4n)$. Thus the geometric mean of the two packing bounds is at most $P^{1/2}M^{O_n(\eta)+o(1)}$ throughout the projected range.

Finally, (1) at $z=0$ gives a uniformly positive lower bound for the exponent of $P$ in occupied groups. This is the input needed to keep the order in the [additive-energy argument](prime-quarter.md#choose-the-order-of-the-relation) bounded. The phase estimate, high-frequency cutoff, and no-collision argument apply unchanged. The omitted tail can be bounded by the all-grid main term because $e\kappa_1<\min\{1,u_{\rm proj}\}$. This proves the theorem.
