# Common quadratic part and the exact polyhedral problem

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [One ray](one-ray.md#one-inequality) · [A polynomial Gram matrix](one-square.md#a-quadratic-family-in-one-integer-parameter) · [Checks](check_parallel.js)

## Two reductions with a face count

Minimize an arbitrary rational cubic on the integer points of
$$
                   H\ge A(z)+\ell_i(z),\quad 1\le i\le k,              \tag{1}
$$
where $A$ is a common positive definite rational quadratic form and the $\ell_i$ are rational affine. The base $z$ runs over the full lattice. All dimensions are allowed. There is only one recession ray.

**Theorem.** This problem reduces effectively to finitely many cubic minimizations on rational polyhedra with at most $k-1$ inequalities each. Conversely a cubic minimization on a rational polyhedron given by $k-1$ inequalities reduces, after the ordinary test for integer emptiness, to a single problem (1) with $A(z)=\|z\|^2$. In both directions the reductions distinguish unboundedness and return a minimizing point when the minimum exists. In particular (1) with two inequalities is unconditionally decidable by [the half-space algorithm](one-square.md#rounding-the-longest-coordinates-first).

These are reductions for arbitrary exact algorithms. There is no assertion that the number of calls or the output length is polynomial in the input length. Neither direction requires an approximation theorem. A polynomial escape in a polyhedral piece lifts to a polynomial escape in (1).

## Moving to the bottom

On progressions of $z$ modulo a common denominator, round each lower bound up by a constant. Retain $z$ in the new integer coordinates. This gives endpoints $S_i(z)=A(z)+L_i(z)$ with the same new positive definite $A$ and affine $L_i$, integer valued on the lattice. Write $s=\max S_i$. The following observations also apply to different positive definite tops $A_i$, provided one, say $A_1$, dominates the others in every direction. In this case set $A=A_1$, so
$$
                 s(z)=A(z)+O(1+\|z\|) .
$$
If there are no base variables the problem is univariate.

As in [the one-inequality proof](one-ray.md#one-inequality), a nonzero coefficient of $H^3$ gives either a downward escape in value or coercivity by $\|z\|=O(\sqrt H)$ for large $H$. Any nonconstant affine coefficient of $H^2$ takes negative values, so a vertical ray suffices, as also for a negative constant. We are left with
$$
                      f=bH^2+q(z)H+c(z),\quad b\ge0,                 \tag{2}
$$
where $q,c$ have degrees at most two and three. Use $q_2$ for the homogeneous quadratic part of $q$. With $b=0$, either some lattice slope $q$ is negative, decidable by quadratic minimization, or we may take $H=s$. With $b>0$ put $D=bA+q_2$. If $D$ is negative somewhere, take lattice multiples of a rational direction there and $H=s$, since the degree-four leading value is $A D$. Otherwise the derivative at $s$ is eventually positive since its quadratic part is $bA+D$. Keep the vertical minima at the finitely many exceptional $z$ and use the lower endpoint everywhere. This loses no better value.

## Cutting the common quartic down to cubics

In the common-top case split into the $k$ polyhedra $P_i$ given by $L_j\le L_i$ for $j\ne i$. On $P_i$ the endpoint expression is
$$
                          A(z)D(z)+C(z),                              \tag{3}
$$
where $C$ has degree at most three and $D=bA+q_2$ is positive semidefinite even in the surviving linear-in-$H$ case. We give an effective reduction of (3) on **any** rational polyhedron $P$.

Skip pieces with no integer point. Split the lattice unimodularly along $\ker D$, writing $z=(v,u)$ with $D=D(v)$ positive definite on the first factor. Let $C_3$ denote the cubic part of $C$. Test whether
$$
            C_3(0,u)\ge0\quad\text{whenever }(0,u)\in\operatorname{rec} P .
$$
This is real algebraic decision. Strict negativity somewhere gives a rational direction by density, hence an integral ray from a feasible integer point. Suppose the test passes.

For every $z\in P$ there is a $z_0\in\operatorname{rec}P\cap\ker D$ with
$$
                  \|z-z_0\|\le C_0(1+\|v\|).
$$
Indeed write $P$ by $Tz\le d$ and apply the linear error bound to $Tz\le0,\ v=0$. For a direct proof take the Euclidean projection onto this cone. Its residual is a nonnegative combination of the active outward normals, including both signs for equalities, by the normal cone formula. Reduce to an independent sublist by removing linear dependencies while keeping coefficients nonnegative. Its coefficients are bounded by a computable constant times the residual length by taking a maximum over the finitely many independent sublists. Take the inner product with the residual. Each active normal contributes at most its positive violation at $z$, bounded here by a constant times $1+\|v\|$. This gives the claimed bound, including when the projection is zero.

Since $C_3(z_0)\ge0$, expanding the difference of the cubics gives
$$
   A D+C\ge c_1\|v\|^2\|z\|^2-C_2(1+\|v\|)(1+\|z\|^2)
$$
with effective $c_1>0$. Comparison to one feasible value bounds $\|v\|$ for all points of interest. Enumerate the remaining integral $v$. Each slice in the $u$ coordinates has only the original inequalities, and (3) is cubic there. If $D=0$ just retain the one slice. This proves the first reduction.

## Enforcing linear inequalities with two degrees of height

Conversely take a nonempty integer problem with objective $f(z)$ of degree at most three and affine inequalities $\ell_i(z)\le0$, clearing denominators so the readings are integral. Put
$$
       d(z)=\max(0,\ell_1(z),\ldots,\ell_{k-1}(z)),\qquad A(z)=\|z\|^2.
$$
For each infeasible integer $z$ we can find a feasible integer $z'$ such that
$$
                            \|z-z'\|\le C d(z).                       \tag{4}
$$
To see effectivity, fix one feasible integer $b$. Form the rational cone of triples $(z,d,s)$ with $s,d\ge0$ and $\ell_i^{\rm hom}(z,s)\le d$, where the superscript homogenizes the affine term by $s$. Compute a finite integral generating list for its lattice monoid. For instance choose integral ray generators including both signs on lineality, and adjoin all lattice points in their bounded sum of unit segments. Taking integer parts in a nonnegative real representation proves generation.

In the decomposition of $(z,d(z),1)$ exactly one summand has last coordinate one. Of the remaining summands at most $d(z)$ have positive middle coordinate. Keep the first coordinates of all remaining summands with $s=d=0$, which are integer recession directions. Add those to $b$ to obtain $z'$. The omitted list and the fixed $b$ give (4) since $d(z)\ge1$.

The readings are affine, so $d(z)\ll1+\|z\|$. Bounding the gradient on the segment in (4) gives
$$
                       f(z')\le f(z)+C' d(z)(1+\|z\|^2).
$$
Use the $k$ inequalities $H\ge A+d(z)$ from the maximum, and minimize the cubic
$$
                         f(z)+M H(H-A(z))                             \tag{5}
$$
for an integer $M>C'$. At any infeasible base $z$ the penalty is at least $M d(z)(1+\|z\|^2)$, strictly more than the cost of moving to $z'$. At any feasible base its least value is zero attained precisely at $H=A(z)$. Thus minima and unboundedness agree, and the full sets of minimizers correspond bijectively. This proves the converse. $\square$

The proof uses a point of the **integer** feasible set in (4). Replacing $z'$ by a real nearest point would lose the integral comparison. The construction makes the modified objective grow to positive infinity on every vertical ray, independently of the polyhedral answer.
