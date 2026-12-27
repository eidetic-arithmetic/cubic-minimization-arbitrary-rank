# The fewest integer rows for parallel shrinking tubes

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Finite certificate on the shifted triangle](fixed-height.md#exact-exclusion-intervals) · [Rows from units](unit-rows.md#2-the-sharp-exponent-for-the-fixed-triangle) · [Variable grids](grid.md#2-why-just-one-projection-suffices)

## The two possible lengths

Fix a real algebraic vector $p=(1,p')$ with $d+1$ rationally independent coordinates, algebraic shifts $u_j=(0,u'_j)$ for $1\le j\le q$, and $C>0$, $\beta>1/d$. Consider integer points of height $t$ in any of the boxes
$$
             x_0=t,\qquad |x_i-p_it-u_{ji}|\le C t^{-\beta}
                    \quad(1\le i\le d).
$$
A row $r=(r_0,r')\in\mathbb Z^{d+1}$ certifies an interval for shift $j$ if, for a fixed $k\in\mathbb Z$, throughout that interval
$$
  k+Cz t^{-\beta}<t\,r\cdot p+r\cdot u_j<k+1-Cz t^{-\beta},
                         \qquad z=\|r'\|_1 .                       \tag{1}
$$
This puts $r\cdot x$ strictly between successive integers. Checking the two ends suffices by convexity of $t^{-\beta}$.

We charge once for a row used on at most one interval per shift. The interval and the gap $k$ may differ across shifts. A repeated use in a different gap on the same shift costs another row. Let $N(T,X)$ be the minimum charge to cover $[T,X]$ for all shifts. One may instead cover just the integer heights by consecutive integer blocks with the same gap rule.

Call a shift **rationally centered** if
$$
                         u_j=c_jp+v_j,\qquad v_j\in\mathbb Q^{d+1}.
$$
The representation is unique and $c_j\in\mathbb Q$. Let $K$ be the fewest integer rows $b$ needed so that each rationally centered shift has $b\cdot v_j\notin\mathbb Z$ for at least one of them. Set $K=1$ when there are no such shifts and $K=\infty$ if any $v_j$ is integral. In every other case this is an ordinary finite covering problem on residue classes modulo a common denominator.

**Theorem 1.** Put
$$
 F=\log(d\beta),\qquad S=\log\left(\frac{d(\beta+1)}{d+1}\right).
$$
Then $0<S<F$, and for every sufficiently large fixed $T$,
$$
              N(T,X)\ \sim\ \frac{\log\log X}{\max(S,F/K)}.            \tag{2}
$$
For rational exponents, computable algebraic data and a specified rational loss in the rates the large-scale bounds are effective. The asymptotic itself follows from the classical Subspace Theorem. Effectivity uses [OpenAI, Theorem A via the linear exceptions theorem](../general/diagonal.md#1-a-uniform-statement-for-arbitrary-scales).

For a single shift the faster rate holds exactly when the affine line misses the integer lattice. A rational point alone need not slow the test. For the [fixed triangle](fixed-height.md#an-explicit-width) the first two nontrivial offsets have different rational ratios to the irrational coordinates, so the line has no rational point. Thus the leading count is $\log\log X/\log(5/2)$. With zero shift it becomes $\log\log X/\log(5/4)$. These are costs of interval proofs using (1). They give no lower bound on other methods of exclusion.

For multiple shifts take $u'_j=h/2$ for all nonzero $h\in\{0,1\}^d$. The residue tests must have trivial common kernel modulo two, so $K=d$. With $d=5$ and $\beta=1/2$, one slower row per interval beats batches of five faster ones. Restricting $h$ to the first two coordinates instead gives $K=2$, and the batches win.

## Steering all the phases

Write $U$ for the matrix with columns $u'_j$ and define
$$
 A=\{m\in\mathbb Z^q: Um=x'-x_0p'\text{ for some }(x_0,x')\in\mathbb Z^{d+1}\},
 \quad
 G=\{y\in(\mathbb R/\mathbb Z)^q:m\cdot y=0\pmod1\ \ (m\in A)\}.
$$
The witnesses $x_0(m),x'(m)$ are unique by independence. This gives an additive map on $A$. Both the lattice of relations and the component group of $G$ can be found by rational linear algebra on algebraic coordinates and Smith normal form.

**Lemma 2.** Fix $\eta>0$ and put $H=R^{1/d+\eta}$. For bounded real $\kappa$ and any $y\in G$, there is an integer row with
$$
 R\,r\cdot p=\kappa+O(R^{-\delta}),\qquad z/H=O(R^{-\delta}),\qquad
       (r\cdot u_j)_j=y+O(R^{-\delta})\pmod1                         \tag{3}
$$
as $R\to\infty$, for some uniform $\delta>0$. Conversely any limiting phase vector as $r\cdot p\to0$ belongs to $G$.

**Proof.** For the converse pair a row with $Um=x'-x_0p'$. The phase against $m$ is $-x_0(m)\,r\cdot p$ modulo one.

Use the lattice of vectors
$$
             \big(R\,r\cdot p,\ r'/H,\ U^t r'-k\big),
                      \quad (r,k)\in\mathbb Z^{d+1+q}.
$$
Its dual consists of
$$
         (x_0/R,\ H E,\ m),\quad E=x'-x_0p'-Um,\quad
               (x_0,x',m)\in\mathbb Z^{d+1+q}.                       \tag{4}
$$
We first show that dual vectors of norm $\le R^\rho$ have $E=0$, for fixed sufficiently small $\rho>0$. Their ordinary integer coordinates are polynomially bounded in $R$. On each fixed rational subspace $V$ of dimension $l$ take a maximal independent selection of the $E_i$, of rank $h$. If $h=0$ we are done on that subspace. Otherwise there are two cases.

* If $(1,p',0)\notin V_\mathbb R$, complete the selection by $m$-coordinates, since the common kernel of the errors and these coordinates is the line through $(1,p',0)$. The product of the selected forms is at most $R^{l\rho}H^{-h}$ in absolute value.
* If $(1,p',0)\in V_\mathbb R$, rationality and independence imply that $V$ contains the whole $x$-space. Thus $h=d$. Complete with $x_0$ and independent $m$-coordinates. The product is at most $R^{l\rho+1}H^{-d}$.

Both bounds save a fixed power of $R$ if $(d+1+q)\rho<\min(1/d,d\eta)$. Apply the product form of the [linear exceptions theorem](../general/diagonal.md#1-a-uniform-statement-for-arbitrary-scales) on $V$ with a smaller loss than that saving, allowing for the polynomial height bound. Recurse on the finitely many proper rational exceptions. In dimension one the same bound follows directly by homogeneity. This proves the claim, including on subspaces where only some of the errors survive.

Let $D$ be the lattice of exact dual vectors $E=0$ and $W=(\operatorname{span}D)^\perp$. A fixed basis of $A$ gives a uniformly bounded basis of $D$. The projection of the dual to $W$ has first minimum $\gg R^\rho$. Indeed, lift a nonzero projected vector and subtract an element of $D$ to leave bounded component perpendicular to $W$, then use the claim. This projected lattice is the dual of the primal lattice intersected with $W$, as is seen by extending a basis of the primitive sublattice $D$ to a dual basis and taking its reciprocal basis. By transference between the first dual and last primal minima, the intersection has covering radius $O(R^{-\rho})$ inside $W$.

Choose a bounded lift of $y$. Adjust it by $O(1/R)$ to $y_R$ so that
$$
        m\cdot(y_R-y)=-\kappa x_0(m)/R\qquad (m\in A).
$$
Solve on a basis of $A$. Then $(\kappa,0,y_R)$ pairs integrally with $D$. By the same basis extension it belongs to a translate of $W$ by a primal vector. Apply the covering bound there to obtain (3).

## Two ways to cover a long interval

For any residue row $b$ we can choose $y\in G$ with
$$
  y_j=b\cdot v_j\pmod1\quad\text{at rational centers},\qquad
  y_j\ne0\pmod1\quad\text{elsewhere}.                              \tag{5}
$$
Indeed extend $m\mapsto b\cdot(x_0(m),x'(m))$ from $A$ to a real linear functional on $\mathbb R^q$ and take its coefficient vector modulo one. A coordinate vector belongs to the real span of $A$ exactly when a positive integral multiple belongs to $A$, equivalently when the corresponding shift is rationally centered. For that multiple the witness is the same multiple of $v_j$. All other coordinates can be kept off the integers simultaneously by a generic choice of extension. A rational choice suffices.

Fix a small $\epsilon>0$. For any such $y$ choose a positive constant $\kappa<1/8$ less than a quarter of every nonzero coordinate distance to the integers. Use (3), with $\eta$ small compared to $\epsilon$.

* All coordinates with $y_j\ne0$ admit (1) throughout $[R^{1/(d\beta)+\epsilon},R]$. The drift is at most $2\kappa$, the phase error is $o(1)$ and $Cz t^{-\beta}=o(1)$.
* For $y_j=0$ we have a rational center. Since $r\cdot v_j$ has bounded denominator and differs from $r\cdot u_j$ by $O(1/R)$, it must be integral for large $R$. The displacement from this integer is $(t+c_j)r\cdot p\asymp t/R$, positive and below $1/2$ at large heights up to $R$. It dominates $Cz t^{-\beta}$ throughout
$$
              [R^{(1+1/d)/(\beta+1)+\epsilon},R].
$$
Indeed $R z/t^{\beta+1}\ll R^{\eta-(\beta+1)\epsilon}$.

In the coordinate $\tau=\log\log t$ these intervals have lengths tending to $F$ and $S$, respectively, as $\epsilon\downarrow0$. Thus we may either use one row for all shifts at the shorter length, or use the $K$ rows from a minimum residue cover at the longer length when $K$ is finite. The construction works for every sufficiently large right endpoint. Concatenate intervals with any fixed small loss in length. A fixed initial segment can be covered at a coarser fixed loss before sending the loss to zero. This proves the upper bound in (2).

## Why mixing the lengths cannot save rows

Write $s=|r\cdot p|$. Independence and the Subspace Theorem give, for every $\nu>0$,
$$
                 s\gg_\nu z^{-d-\nu}\qquad(0<s<1,\ z\ge1).             \tag{6}
$$
To see this, on a rational subspace of dimension $l$ keep $r\cdot p$ and complete with $l-1$ coordinate forms from $r'$. The product bound and descent through proper rational exceptions give exponent $l-1+\nu$ there, since $\|r\|\ll z$ in this range. The zero row never works.

Truncate every supplied interval to $t\ge T_1$, with $T_1$ arbitrarily large and fixed. An interval $[a,b]$ with $b<2a$ has $\tau$-length $O(1/\log T_1)$. For any other interval (1) forces $s(b-a)<1$, hence
$$
                  b<2/s,\qquad z\ll a^\beta.
$$
Here $z\ge1$ since $s<1$. By (6), $\log z\ge(\log(2/s)-O_\nu(1))/(d+\nu)$. If the shift has a rational center and $r\cdot v_j\in\mathbb Z$, then also $Cz a^{-\beta}<s|a+c_j|$, so $a^{\beta+1}\gg z/s$. Consequently all the long intervals supplied by **one** row lie in windows with the **same** right endpoint
$$
          B_r=\log\log(2/s)
$$
and lengths $F+\epsilon$ in general and $S+\epsilon$ at rational centers with integral residue. Choose $\nu$ sufficiently small and then $T_1$ sufficiently large. For integer blocks extend each to $[a,b+1]$ for the covering argument. Using $3/s$ in the definition of $B_r$ absorbs the extra unit, and the same bounds hold.

Suppose $N$ rows are used. Contract the union of all the short intervals in $\tau$, losing total length $O(q N/\log T_1)$. Apply the same nondecreasing contraction to the window endpoints, clipping them to the covered segment if needed. Lengths do not increase. The remaining segment is covered for each shift by the enlarged windows, up to endpoints, which we can include by closure.

Start at the left end of this segment. Always discard endpoints already reached. If the next endpoint is at distance at most $S+\epsilon$, advance to it and charge one row. Otherwise, just to the right of the current position every rationally centered shift must be covered by a row having nonintegral residue for it. These rows end within $F+\epsilon$ of the current position, by taking a right limit. There must be at least $K$ such endpoints counted with multiplicity. With no rational centers one endpoint is still necessary. With an integral center this second alternative is impossible. Advance to the $K$th endpoint and charge $K$ rows. No endpoint is charged twice. Thus
$$
 \log\log X-\log\log T_1
 \le N\left(\max\{S+\epsilon,(F+\epsilon)/K\}+O(q/\log T_1)\right).
$$
First let $X$ grow, then let $T_1$ grow and $\epsilon$ decrease to zero. This proves (2).

The [finite triangle calculation](fixed-height.md#exact-exclusion-intervals) needs only the first, nonzero-offset case of (1). Its numerical verification is independent of all the asymptotic thresholds used here.
