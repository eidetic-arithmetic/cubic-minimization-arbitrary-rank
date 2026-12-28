# Exact reference solver

[one_square.py](one_square.py) implements the constructive part of the paper with exact SymPy integer and rational arithmetic. Run from this directory with Python 3.12 and SymPy 1.14.0. The script [check_solver.py](check_solver.py) checks expected answers and verifies returned witnesses by substitution. Use `leancap-run python3 -B check_solver.py` on the shared machine.

## What the result means

- `flag == "minimum"` gives a rational `value` and an attaining integer `point`.
- `flag == "unbounded"` gives an integer polynomial `path` whose value tends to negative infinity.
- `flag == "empty"` means the feasible lattice is empty.
- `coercive` means every sublevel is finite, including on an empty domain. When it fails with finite minimum, `path` has constant value, possibly above the minimum. All paths depart to infinity, have integer coefficients in the exported symbol `STEP` and are feasible for every integer step starting at zero.

The implementation has no numerical tolerances or assumed search radii. Determinant residues, denominators, finite exceptions and lattice point sets can all be large. This is a reference algorithm for the decision theorem. It makes no runtime guarantee beyond termination with sufficient resources. The complexity proof in the paper uses short certificates and groups of equal degrees.

## Polynomially parametrized quadratic

```python
import sympy as S
from one_square import STEP, minimize_parameter

j, u, v = S.symbols("j u v")
ans = minimize_parameter((2*u + j*v - 1)**2 + (j-1)**2, j, (u, v))
assert ans.value == 0 and not ans.coercive
```

The domain is $j\in\mathbb N$, $(u,v)\in\mathbb Z^2$, with coordinates returned in that order. Any finite number of free variables and polynomial degrees in $j$ are allowed. Total free degree is at most two.

The implementation uses the following equivalent choices in the parameter lemma.

1. For a real symmetric $H$, $\det(XI+H)$ has all coefficients nonnegative exactly when $H$ is positive semidefinite. A negative eigenvalue gives a positive root. Isolate every real root of each coefficient in $j$ and sample adjacent integers, also checking zero. This detects negativity on any integer interval, including an unbounded one. A fixed positive definite quadratic is minimized inside the ellipsoid given by rounding its real centre. At each coordinate its projection is bounded by the corresponding diagonal entry of the inverse times the available cost. Integer square roots give closed intervals.
2. The polynomial basis reduction uses parity and the leading matrix of the proof. To enumerate residue representatives after the change of basis $V$, start with zero and add standard vectors, retaining only distinct coefficient vectors of $\operatorname{adj}(V)r$ modulo $|\det V|$. Equal keys imply that the difference lies in $V\mathbb Z[j]^m$. The keys form a finite additive group generated as a monoid by these steps. This can leave harmless duplicates after specialization.
3. At each step take **one** coordinate $i$ of maximal diagonal degree in the active Gram matrix $G$. Independent mean-preserving adjacent rounding costs at most $\operatorname{tr}(G)/4$. Thus the squared distance from the real centre in coordinate $i$ is bounded by $R=\operatorname{tr}(G)(G^{-1})_{ii}/4$ for every optimum. The scaled positive definite limit gives a finite limit of $R$. A rational comparison with an integer square and root isolation bound the offsets on a tail. At an uncoupled coordinate use the floor of the centre plus $1/2$, including the sign of the proper remainder. Recompute the conditional centre at each recursion.
4. Polynomial candidates are feasible on the **entire** indicated residue class even when their optimality is guaranteed only on its tail. Optimize each on the whole nonnegative progression using derivative roots. Solve the finitely many parameters below the maximum cutoff, optionally pruning them with the real minimum as described below. The union contains a minimizer on each bounded fibre. A discarded kernel gives a constant line, and otherwise infinitely many bounded minima force one polynomial branch to be bounded above at infinitely many arguments. The same computation detects that branch. Finally rescale the step by a common denominator.

The [exception filter](one_square.py#L419) works after negative directions and common-kernel drift have been excluded. On the active coordinates put $D=\det G$ and let $N$ be the determinant bordered by the transformed linear coefficient and the scalar cost. At $D>0$, the real minimum $N/D$ bounds every coset from below. Given a feasible upper bound $U$, isolate the roots of $D$ and $N-UD$ to retain every singular fibre and every parameter where the real minimum is below $U$. Other nonsingular fibres of the finite prefix cannot improve the answer. They have finite sublevels in the active coordinates. The common kernel is handled separately. If $N/D\to+\infty$, the same filter can replace the entire tail calculation. The implementation does so when the list from the value at zero has at most 32 entries, falling back to the general argument for longer lists. This choice affects runtime only.

## One squared coordinate

```python
import sympy as S
from one_square import minimize

x, t, v = S.symbols("x t v")
q = x**2 - t
f = (2*v-t)**2 + (x-1)**2
a = minimize(f, q, (x, t, v))
b = minimize(f, q, (x, t, v), equality=True)
assert (a.value, a.coercive, b.value, b.coercive) == (0, False, 1, True)
```

Use rational polynomials $f,q$ of degrees at most three and two. Supply `origin=p, basis=B` for the affine lattice $p+B\mathbb Z^m$ with rational entries and independent columns. The default is the whole integer lattice. **Outputs are in the lattice coordinates.** Both the semidefinite condition and rank refer to the quadratic part after substitution. The solver accepts every rank at most one, and higher ranks when the linear term vanishes on the kernel. At higher ranks with a height, it detects empty equality domains and accepts all objectives whose degree after restriction is at most two. It raises `ValueError` for a genuine cubic on a nonempty higher-rank domain with a height.

[Domain reduction](one_square.py#L691) splits the saturated lattice kernel and the height form by Smith reduction. With no height, enumerate the finite transverse ellipsoid, including the zero-dimensional case. With a height and a single square, take all residues modulo the coefficient denominator of the parabola and retain integral heights for equality. On the epigraph the rounding offset is constant on each class.

[Free blocks](one_square.py#L516) are checked at every integer endpoint by root isolation. The derivative matrix in the height must also be positive semidefinite. Common kernel drift is tested at three abscissas and three heights above each endpoint. The [normal form](one_square.py#L576) reads the cubic sign **after** the first translation. The implementation minimizes on the original grid throughout.

For zero cubic coefficient write $v_{\rm old}=v+\eta(x,t)$ after both translations. When the quadratic height coefficient vanishes, substitute $v_{\rm old}-\eta(x,t)$ in the slope. This is a quadratic on the unrestricted integer lattice in $(x,t,v_{\rm old})$. If $P$ clears the denominators of $\partial_t\eta$, increasing the height by $kP$ and the old vector by $kP\partial_t\eta$ preserves both integrality and the translated vector. Thus every slope tested occurs on a feasible progression. The first heights are exactly $s(x)+k$, $0\le k<P$. For a positive quadratic coefficient, add every fixed abscissa where the derivative comparison might fail.

For positive cubic coefficient the [cutoff](one_square.py#L656) removes $u$ from the rescaled comparison by translating it by $C^{-1}r_u$. With $D=B_{uw}(x)$ the adjusted coefficients are
$$
q=q_1-2\ell_u^T C^{-1}r_u,\qquad c=c_1-r_u^T C^{-1}r_u,\qquad r=r_w-D^T C^{-1}r_u.
$$
They have degrees at most $3,4,3$. For $s=s(x)>0$ the four tests
$$
a s^4/2-r^T A_1^{-1}r \pm q s^2 \pm 2 c s > 0
$$
ensure a rescaled gap of at least $a(t-s)/2$ for every $t>s$. The two signs are independent. The solver also checks $m_0-\operatorname{tr}(H(x,s))/4+as^2/2>\max(0,m_0)$. Root isolation gives the tails for these positive-leading polynomials. The proof uses endpoint rounding in **both** blocks and never inverts $H(x,s)$. The finite exceptional abscissas receive their full height ranges.

## Arbitrary polynomial height

```python
from one_square import minimize_height

solution = minimize_height(t**2 - (x**2 + 50)*t, x**4, x, t)
assert solution.value == -729 and solution.point[1] == 27
```

[This interface](one_square.py#L964) uses coordinates `(x, t, *free)` for `minimize_height(f, s, x, t, free=(), equality=False)`. The objective has rational coefficients and total degree at most three. The graph or epigraph may have **any** univariate height $s\in\mathbb Q[x]$, including negative-leading and odd-degree polynomials.

The [proof](One-versus-Two.tex#L256) splits off graphs and affine constraints. The positive cubic comparison still applies for even degree at least two with positive leading coefficient. For degrees above two the positive quadratic height coefficient gives an eventually positive derivative at the graph regardless of the $x^2t$ term. Otherwise one tail falls superlinearly. A nonzero positive semidefinite height matrix fails the fibre test on that tail. A positive cubic height coefficient gives descent already at the graph. With zero cubic and positive quadratic height coefficient the vertex is independent of the shifted free vector. For each first height $e$ in a period $P$ the [nearest feasible step](one_square.py#L921) is
$$
\max\bigl(0,\lfloor (h-e)/P+1/2\rfloor\bigr)
$$
for vertex $h$. Rounding has a fixed offset on each denominator class. Use univariate root isolation to split the two tails from the finite middle. Each retained point has only finitely many lifts in any sublevel.

Run `leancap-run python3 -B check_heights.py`. [The tests](check_heights.py) include 29 cases, with interior escape despite a finite graph minimum, and 60 independent optima from 2,445 feasible points of the triangular boxes at seed `28122026`.


## Classification and arbitrary rank

```python
import sympy as S
from one_square import classify, minimize

x, y, t = S.symbols("x y t")
q = x**2 + y**2 - t
data = classify(q, (x, y, t))
assert data.rank == 2 and data.height and data.point == (0, 0, 0)
assert not data.decidable_with_free_coordinates
assert classify(2*q+1, (x, y, t), equality=True).point is None
assert minimize((t-3)**2, q, (x, y, t), equality=True).value == 1
```

[The classifier](one_square.py#L887) accepts the same lattice arguments. `height` says that the linear term is nonzero on the kernel of the quadratic part. `point` gives a feasible lattice vector, or `None` for the empty set. The classification refers to all cubic objectives after allowing **arbitrarily many additional free integer variables**. The three-dimensional domain in the example itself has a decision procedure.

[Quadratic objectives](one_square.py#L738) at higher rank use the following alternatives. On a nonempty graph or epigraph, test the constant free block and drift. An affine drift vanishing at one first height and at the next two bottom points along every coordinate direction of the same residue vanishes identically, by second and then first differences. With drift absent the real minimum in the active free coordinates is
$$
a t^2 + b(x)t + c(x).
$$
For $a>0$, minimize $b+as/2$ and $c+Rs$ on the full base lattice to obtain lower bounds $L,M$, doubling $R$ until the second is bounded below. The leading matrix of $s$ is positive definite. At $t\ge \max(0,s(x))$ the cost is at least $a t^2/2+(L-R)t+M$. The value at the initial point therefore gives an effective upper bound on $t$. Enumerate the resulting ellipsoid of $x$, feasible heights and free minima exactly.

For $a\le0$, [refine the residues](one_square.py#L719) by the denominators of the derivatives of the free centre. On each class of $(x,t)$ the difference of centres is integral. Translate one optimal integer free vector by that difference. For $a<0$ the first height then gives a negative-leading quartic on a base line. At $a=0$ test the affine slope on the full base lattice for epigraphs. A negative value descends vertically. If the slope is identically zero, vertical motion gives a constant path. Otherwise a nonnegative affine function on the full lattice is a positive constant. Minimization at the first height in each class reduces to an unrestricted cubic. In the graph case omit the slope test.

## Verification

The deterministic suite checks 26 parameter families, 46 explicit domains, four lattice cases and eight invalid or unsupported inputs. It also compares **110 exact minima** with a separately bounded direct search. The seed is `12282026`. In each comparison the origin is feasible, three coordinate squares give the search intervals from its cost, and every remaining summand is nonnegative on the domain. For the height tests $x^2+sx\ge0$ for $s\in\{-1,0,1\}$ and every integer $x$, so the multipliers used there are nonnegative. The 28 December replay inspected 9,145 feasible points. The comparator evaluates integer expressions directly.

Every returned test point is substituted back. Every tested path has integral coefficients and a nonconstant component. The checks use leading signs for descent, exact identities for the equalities and square-free decomposition with Sturm counts for the stronger real-ray inequalities satisfied by these examples. The general API requires feasibility only on nonnegative integer arguments. These are finite regression tests. The universal claims and termination rest on the proofs.

[Classification tests](check_classification.py) cover 30 domains, 30 explicit objectives and 24 independently bounded exhaustive comparisons on 215 feasible points. The latter include sheared coordinates, half-integral centres and either a quadratic or a linear height price. Run `leancap-run python3 -B check_classification.py`.

[Stress tests](check_stress.py) use seed `20261228`. Run `leancap-run python3 -B check_stress.py`. The first 48 optima cover shears of a cubic with blocks
$$
 (U+XW-e+hT)^2 + (pT-X(X-s))W^2 .
$$
Here $s\in\{-1,0,1\}$. The quartics cancel and both summands are nonnegative on the integer domain. Four more squares give the comparison box of 11,161 feasible points. For another 22 optima an upper bound controls each of three triangular expressions, successively bounding $W,V,U$ with nonunit diagonal coefficients allowed. This gives 5,013 points. A further 32 cases have a moving kernel at the first height. Both the zero line and descent along it are tested.

A separate seed `879` forces the integer calculation when the real minimum is constantly zero. Three triangular equations with diagonal $D,E,F$ have a unique real solution for each parameter. Clearing denominators shows integrality repeats modulo $DEF$. Each nonzero cost at $j\ge0$ is at least $1+j$. The comparison searches a full period for zeros and all possible improvements below the origin bound. Of 12 exact integer minima, seven are zero with infinitely many lifts and five are positive and coercive. The enumeration visited 624 points.
