# Four variables on a convex quadric

**Jason Gray and Nick Etz · Eidetic Arithmetic**

27 December 2026 · Research draft with OpenAI Codex assistance in proof and exposition · [Exact checks](check_binary_base.py)

## The decision in four variables

**Theorem 1.** In at most four integer variables there is an unconditional algorithm to minimize any rational polynomial of degree at most three subject to a single rational convex quadratic inequality. It detects emptiness, detects unboundedness below, and otherwise gives the exact minimum and an attaining point. The same theorem holds for equality in place of inequality, and on any rational affine lattice of rank at most four in any ambient dimension.

In the unbounded case one can produce a path escaping to minus infinity. An integral polynomial path in lattice coordinates suffices, or one can take polynomial coordinates in a binary Pell orbit with fixed initial point and step. It is decidable whether any escaping polynomial lattice path exists.

The [minimal counterexample to polynomial escape](Zero-Cost.tex#L230) has four variables. Its two irrational lines cause no difficulty for a decision. They carry their own periodic lattice motion. We prove a more general statement with no dimension bound on the part of the problem that is quadratic in the free coordinates.

**Theorem 2.** Write $x\in\mathbb Z^d$, $t\in\mathbb Z$, $u\in\mathbb Z^m$ and take
$$
             t\ge s(x),\qquad s_2=A>0,                             \tag{1}
$$
or its boundary, with $s$ rational quadratic of positive definite top $A$. Suppose a rational cubic has no pure cubic in $u$. Write its quadratic block in $u$ as
$$
                     tD+B(x),\qquad B\ \text{affine}.
$$
Here $M[y]$ denotes $y^tMy$. There is an exact decision with the same path alternatives in either case below.

1. $D$ is positive definite, with any $d,m$. In fact the height inequality can be the intersection of two bounds as in (1) whose quadratic parts differ by rank at most one.
2. $D=0$ and $d\le2$, with any $m$.

For the two-bound extension only the inequalities are asserted. Fixed rational translates and congruences defining a full lattice coset are allowed throughout. Split first into independent residue classes using a scalar multiple of the full integer lattice in the given lattice, and then reparametrize. All finite residue splittings below keep integer variables on a full grid. When an escape is polynomial with rational coefficients giving integral lifts on a progression, take a further progression with a step divisible by all denominators, beginning at an admissible point. This gives integral coefficients in the original lattice coordinates.

For $d\le2$ the two conditions cover every scalar block after testing negative directions. The [hard rank-two construction](One-or-Two-Squares.tex#L205) has a nonzero singular $D$. The [hard one-free-coordinate construction](one-free-hard.md#the-cubic-identity) has constant block but a larger base.

## Any binary quartic on a lattice

**Lemma.** An arbitrary rational polynomial of degree at most four on a full rational lattice coset in the plane has an effective minimum or an effective certificate of unboundedness. In the unbounded case it is decidable whether a polynomial lattice path escapes.

Absorb the grid into the polynomial and write $F=F_4+\cdots+F_0$ by homogeneous degrees. A nonzero odd top or a negative direction gives escape along an integral line. Degrees at most two use the [quadratic algorithm](one-ray.md#one-inequality). From now on $F_4$ is nonzero and nonnegative on the real plane. It is coercive if positive away from zero, with an effective search by comparison with $F(0)$ and a positive lower bound on the unit circle. All directional tests and strict lower bounds below can be obtained by real algebraic decision.

A real projective zero has even multiplicity, as does each conjugate as a factor over the algebraic closure. This leaves three possibilities.

### Rational zero lines

A single line of multiplicity four can be made $x=0$ by a unimodular change of variables. The only term of degree above two in the other variable $y$ is a possible constant times $y^3$. If present it gives escape. Otherwise use [one-parameter quadratic minimization](One-or-Two-Squares.tex#L73) with parameter $x$ on its two tails. This produces a polynomial path whenever unbounded.

Suppose instead that all zero lines are rational and double. If $F_3$ does not vanish on one, use one sign of its integral direction. Otherwise, near each such line $L=0$, use a primitive integral normal form $L$. At $r=\|(x,y)\|\ge1$ we have
$$
                F_4\ge c r^2 L^2,\qquad
                |F-F_4|\le C r^2(1+|L|).
$$
Indeed $F_4/L^2$ is positive on that line away from zero and $L$ divides $F_3$. Thus a fixed sublevel bounds $|L|$ in its neighborhood. Away from all the lines it bounds $r$. Take the sublevel of $F(0)$. On each of the finitely many affine lines of integral $L$ value left, $F$ has degree at most two in the running coordinate. Minimize there, keeping any escaping line. Taking the entire lines is legitimate, since every one of their points is allowed.

### Two irrational lines

The remaining case is $F_4=\gamma h^2$ with $\gamma>0$ rational and $h$ a rational binary quadratic with two real irrational lines. Divide the objective by $\gamma$. We give details of the orbit operation used twice here.

For any rational translate of the plane lattice, there is an effective linear transformation preserving that coset and $h$, expanding on one null line and contracting on the other by reciprocal positive factors. In rational coordinates and up to a nonzero rational multiplier, $h$ is $X^2-DY^2$ with $D$ a positive nonsquare integer. After a common scaling, the transformed lattice coset consists of a nonempty union of residue classes of $\mathbb Z^2$ modulo some $N$. Use multiplication by a norm-one Pell unit $\epsilon>1$ in $\mathbb Z[\sqrt D]$, raised to the order of its matrix modulo $N$. Either limit line and either orientation are available by using the map or its inverse and choosing an initial point in an open half-plane. Such a point exists since a full lattice coset meets every open cone. This gives unbounded sequences on the chosen ray in the sense of limiting direction, with **constant** $h$.

For a specified nonzero level of $h$, balance the two embeddings by a power of this same unit until the absolute first embedding is between $1$ and the expanding factor. The other embedding is bounded by the norm. The resulting bounded box gives a finite decision on the original coset and a representative whenever the level occurs. At zero test the origin. This proves every Pell assertion needed here.

If $F_3$ does not vanish on a null line, choose the orientation on which it is negative. The constant-level orbit gives escape. Otherwise $F_3=hL$ with $L$ rational linear, using the rescaled coefficients. Complete the square,
$$
                 F=(h+L/2)^2+R_2+R_1+R_0 .
$$
The form $h$ has invertible matrix, so a rational translation removes the linear part inside the square. Absorb the resulting constant and its cross term into the lower polynomial. On the translated lattice coset this gives
$$
                          h^2+P_2+P_1+P_0 .                         \tag{2}
$$
If $P_2$ is negative on a null line, use another constant-level orbit. If positive on both, it dominates the lower terms on neighborhoods of the lines. Elsewhere $h^2$ dominates. This is effective coercivity. If $P_2$ vanishes on one line, rationality makes it a multiple of $h$. A nonzero $P_1$ gives escape along the appropriate orientation of a null line. Otherwise minimize the resulting monic quadratic in $h$ by testing the finitely many levels that can improve or match a given feasible value. The levels belong to a fixed rational grid.

Every polynomial path taking lattice values at all large integer arguments has rational coefficients, by interpolation. A nonconstant such path of degree $j$ has a nonzero rational leading pair. Thus $h^2$ has degree $4j$ on it with positive leading coefficient. In this irrational case **every** such path goes uphill, including in all three unbounded branches. This proves the lemma. $\square$

## When the coefficient of height is positive definite

In (1) or the two-bound extension write $M=tD+B(x)$, $D>0$. The free part of the objective is
$$
          u^t M u+2u^t\big(t^2a+t\ell(x)+P(x)\big),                  \tag{3}
$$
where $\ell,P$ have degrees at most one and two. As $t$ grows on the feasible set, $1+\|x\|=O(\sqrt t)$. Thus outside an effective finite set of base points,
$$
                         c t I\preceq M\preceq C t I .
$$
Here and below the bounded exceptional sets are found by coefficient sums and rational eigenvalue bounds. A base point means $(x,t)$, and we minimize separately on each exceptional fibre by rational quadratic minimization.

Choose a rational vector $v$ and an affine vector $w$ by
$$
                    Dv=a,\qquad Dw=\ell-Bv.
$$
Then
$$
      M(tv+w)=t^2a+t\ell+Bw,\qquad \|P-Bw\|=O(t).
$$
Consequently the real center in (3) lies within bounded distance of $-tv-w$. The integer minimizers are within bounded distance of that center, since rounding coordinates gives a cost loss at most $Ctm/4$, while squared distance costs at least $ct$ per unit. Every integer minimizer therefore occurs among
$$
                       u=-tv-w+\delta                              \tag{4}
$$
for an effective finite set of rational vectors $\delta$, independent of the base. Indeed $tv+w$ has a fixed denominator.

For each $\delta$ keep the base residue classes where (4) is integral. Substitute (4) and optimize the resulting **cubic** on the entire base of each class. This introduces no infeasible point, and avoids putting a lower cutoff on the height. Together with the separately treated fibres it gives the exact answer.

For one inequality invoke [one-ray minimization](one-ray.md#one-inequality). For two use [the rank-one switch](one-switch.md#the-sharp-distinction) and its [polynomial path theorem](small-certificates.md#two-positive-definite-bounds-with-a-rank-one-difference). For equality split into the base classes where the endpoint is integral and in the required progression. Substituting it gives, for an objective $a_0t^3+b(x)t^2+q(x)t+r(x)$, successively the possible leading terms $a_0 A^3$, $b_1 A^2$ and $A(b_0 A+q_2)$. The first two, when present, give effective coercivity or an escaping direction. For the last use the [kernel argument](one-ray.md#removing-the-last-quartic), including the possibility $b_0 A+q_2=0$. These arguments use polynomial lifts in every escape case.

## When the free quadratic block is independent of height

Take $D=0$. First refine the base grid for the fractional part of $s$, discarding incompatible classes in the equality case. A nonconstant affine matrix $B(x)$ has a negative quadratic evaluation somewhere on every remaining full grid, by testing a vector whose evaluation has nonconstant linear part. This gives a line of escape on a fixed fibre. The same holds for any negative direction of a constant block. With $B$ constant semidefinite split its rational kernel unimodularly. A linear coefficient on the kernel that does not vanish on the feasible base gives another such line. The test is polynomial identity, after substituting the endpoint for equality, and on the whole base for the inequality by varying $t$ first. We can therefore discard the kernel. An empty block is allowed below.

Write the remaining free part as $B[u]+2u^tP(x,t)$ with $B$ constant positive definite and $\deg P\le2$. Completing the square gives $-B^{-1}[P]$ plus a rounding cost. The center $-B^{-1}P$ modulo the integer lattice is fixed on each of finitely many residue classes of $(x,t)$. The least cost and an offset attaining it on that class come from a fixed positive definite quadratic minimization. Thus the remaining function is
$$
       g(x,t)=a t^3+b(x)t^2+q(x)t+r(x)-B^{-1}[P(x,t)]             \tag{5}
$$
with the rounding constant included in $r$, and $\deg b,q,r\le1,2,3$ respectively.

Refine the $x$ classes again so the least allowed $t$ on a class is $s(x)$ plus a fixed rational constant. This uses a modulus divisible by the height step times a denominator for $s$. For equality discard classes that do not give the required height residue. Write $s_*$ for the least allowed height. We keep the original physical height coordinate until after differentiation.

Take $d\ge1$, as a base of dimension zero is already the one-parameter quadratic problem. If $P$ contains a nonzero $t^2$ coefficient, the endpoint has strictly negative degree-eight top, giving escape. Now write
$$
                  P=t\ell(x)+P_0(x),\qquad
     K=a A-B^{-1}[\ell_1],\qquad V=B^{-1}[P_{0,2}],
$$
using subscripts for homogeneous parts. The endpoint sextic is $A^2 K$. A negative direction gives polynomial escape by taking integral steps in the base grid. Hence assume $K\succeq0$ and $a\ge0$.

### Reducing the inequality to its first allowed height

There is nothing to do here for equality. For $a>0$, the derivative on $t\ge s_*$ satisfies, uniformly for large $\|x\|$,
$$
       \partial_t g=3a t^2-2tB^{-1}[\ell_1]+O(t^{3/2})
                     \ge a t^2-O(t^{3/2}).
$$
Indeed $B^{-1}[\ell_1]\le a A$ and $A\le t+O(\sqrt t)$. Optimize separately in $t$ for the bounded exceptional $x$.

For $a=0$ we have $\ell_1=0$, giving
$$
                 g=\beta(x)t^2+Q(x)t+R(x),
      \qquad  \deg\beta,Q,R\le1,2,4,\qquad R_4=-V.
$$
If $\beta$ is ever negative take a vertical progression. Otherwise $\beta$ is constant. When zero test $Q$ for a negative value on the class by quadratic minimization. A negative value gives vertical escape and otherwise $s_*$ suffices. For $\beta>0$ test the endpoint quartic
$$
                          A(\beta A+Q_2)-V .                          \tag{6}
$$
A negative direction again suffices for escape. In the absence of one, $\beta A+Q_2\ge0$ since $V\ge0$. The derivative at $s_*$ has positive definite quadratic part $\beta A+(\beta A+Q_2)$, and the derivative increases with height. Thus again the first allowed height suffices outside an effective finite set of $x$.

### Removing the sextic

The endpoint polynomial $G=g(x,s_*(x))$ has highest possible part $G_6=A^2 K$. Absorb the base grid into the variables, transforming these homogeneous parts accordingly. If $K=0$ a nonzero quintic gives polynomial escape by oddness. Otherwise only degree at most four remains in this case, covered by the lemma (or univariate minimization). For $K\ne0$ use a unimodular split $x=(v,w)$ with $w$ on the rational kernel of $K$. A nonzero restriction of $G_5$ to the kernel gives escape on a line in the base. In its absence, for $\rho=\|x\|\ge1$,
$$
            G(x)\ \ge\ \rho^4(c\|v\|^2-C\|v\|-C).
$$
Indeed every fifth-degree term has a factor in $v$. This bounds $v$ effectively on the sublevel of $G(0)$. For fixed $v$ only degree at most four in $w$ remains. The lemma applies again. Lifting the selected $x,t$ back through the fixed rounding offset gives the stated paths or a minimizer.

In fact, the same proof for $a>0$ works with arbitrary $d$ if $\dim\ker K\le2$. This includes every $d$ with $m\le2$ and $a>0$, since $B^{-1}[\ell_1]$ has rank at most $m$.

## Completing the four-variable decision

Substitute the lattice first. At rank zero or one use [the one-square algorithm](One-or-Two-Squares.tex#L43). In higher rank split the primitive kernel of the quadratic part of the constraint by an integral basis. If its linear part vanishes there, the positive definite quotient leaves only finitely many transverse points. At any surviving point optimize a cubic on an unrestricted lattice, by the odd leading term or quadratic minimization. This includes full rank.

Otherwise separate a height coordinate by the primitive part of that linear functional on the kernel. Choose sign to obtain (1) or its boundary, testing nonemptiness by the endpoint residue classes. At rank three there are no free variables, already treated by the one-ray and boundary arguments. At rank two there is at most one. A pure free cubic gives escape on a fixed feasible fibre. Without it the scalar quadratic coefficient is $Dt+B(x)$. If $D<0$ use a large feasible height on the inequality or a large feasible base point on the boundary, giving a negative quadratic on a fixed fibre. Otherwise Theorem 2 applies. This proves both theorems.

The procedure also decides the existence of an escaping polynomial lattice path in Theorem 1. All unbounded branches give one except possibly the irrational quartics. Suppose those are the only unbounded branches and a polynomial escape existed. Pass to a progression fixing every necessary residue. Its base $x$ cannot stay bounded by the separate vertical tests. In the constant-block reduction, replacing the free variable by the nearest translate and the height by its first allowed value gives an endpoint polynomial along that same $x$ with value no larger, eventually. In the sextic step the bounded transverse polynomial $v$ must be constant. This would give a polynomial escape for one of the remaining quartics. The irrational-line calculation excludes it. $\square$

## What a constant quadratic block can express

**Corollary.** At each fixed base dimension $d\ge1$, exact minimization of arbitrary rational quartics on $\mathbb Z^d$ and cubic minimization with $D=0$ in Theorem 2 are equivalent by effective reductions. In the latter problem the number of free variables may vary. For the direction from quartics, $\binom{d+1}{2}$ free variables suffice. One can use the ordinary paraboloid, a constant positive definite free Hessian and strictly positive height slope. The result holds for the epigraph and for equality separately.

For the first direction the proof of (5) through the removal of the sextic works in every dimension. Only quartic minimization in dimension at most $d$ is required. Ignore dummy coordinates if needed. A pure free cubic gives immediate escape whenever present and the base is feasible.

Conversely write the desired quartic as $m(x)^t N m(x)+C(x)$, where $m$ lists the quadratic monomials once, $N$ is rational symmetric, and $\deg C\le3$. With $A=\|x\|^2$ we have $A^2=m^t Rm$ for the positive diagonal $R$ with weights one and two. Choose a positive integer $\lambda$ large enough that $B=\lambda R-N$ is positive definite, for example by strict diagonal dominance. Use
$$
      (\lambda A+1)t-A+C(x)+B[u]-2u^t Bm(x).
$$
Its excess over the desired quartic is exactly
$$
                (\lambda A+1)(t-A)+B[u-m(x)].
$$
There is a unique zero-excess lift for each integer base point. This also preserves coercivity, all minimizers and existence of polynomial escape. For coercivity, finitely many base points in a sublevel bound both excess terms. Conversely use the exact lifts. For a polynomial escape the projection must escape in value as well. $\square$

Thus the unresolved rank-two case with more free coordinates must use a moving free block with **nonzero singular height coefficient** $D$. A constant free block, despite allowing arbitrary quartics in the base variables, cannot do it.
