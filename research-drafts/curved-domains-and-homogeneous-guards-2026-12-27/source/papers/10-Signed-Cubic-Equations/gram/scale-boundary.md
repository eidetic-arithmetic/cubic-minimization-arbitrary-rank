# The rank-three boundary for a homogeneous cubic with a real lower bound

**Jason Gray and Nick Etz · Eidetic Arithmetic**

27 December 2026 · Research draft developed with OpenAI Codex assistance in the proof, exposition and [arithmetic checks](check_scale_boundary.py).

## The boundary

Let $F,Q$ be homogeneous rational forms of degrees three and two. Choose either $S=\{Q=0\}$ or $S=\{Q\ge0\}$ in real space. Suppose a rational linear form $y$ is nonzero somewhere on $S$, and for some $\delta>0$ we have
$$
                          y F\ge\delta y^4\quad\text{on }S.             \tag{1}
$$
The supplied $y$ can be tested by real quantifier elimination. Normalize it to a primitive integral form by positive scaling and take a rational positive $\delta$.

**Theorem 1.** In any dimension, existence of an integral point of $S$ with $F=N$ is decidable for every rational $N$ if $\operatorname{rank} Q\le3$. The same decision holds in every rank except possibly the following case. In rational linear coordinates retaining $y$, up to a positive factor and, for equality only, an overall sign, the guard has the form
$$
                      Q=yt-D(x),                                     \tag{2}
$$
where $D$ is positive definite on **at least two** coordinates and the rest are free.

The exception is necessary. The [rank-four construction](scale-break.md#two-active-coordinates-and-rank-four) at $D=X^2+b^2$ has (1) on the inequality and on its boundary. Its decision at one is c.e.-complete with fixed $Q$ and fixed dimension. Extra negative squares in $Q$ give hardness at every larger rank, since the old solutions have equality and extend by zero, and the new inequality implies the old one. Thus for the class (1) the uniform rank threshold is sharp even at a single level.

The theorem is conditional on a real sign and lower bound. It does not settle arbitrary rank-three pairs. The condition that $y$ be nonzero somewhere on $S$ prevents a vacuous test on a linear space. If existence of such a rational scale is promised in rank at most three, one can find it by enumeration. The proof permits fixed congruences on the input coordinates as well, for $N\ne0$.

A second result, used when the hyperplane $y=0$ cuts the quadric in an indefinite form, treats simultaneous quadratic equations. It also resolves a case in which no rational positive semidefinite combination exists.

## Two quadratic values with a semidefinite combination

**Theorem 2.** Let $A,B$ be rational quadratic forms. Suppose $sA+tB$ is positive semidefinite for some real $(s,t)\ne(0,0)$, allowing the zero form. Simultaneous representation of **every** prescribed rational pair by $(A,B)$ is decidable on the integers, also with congruence conditions. One can retain prescribed values of rational linear forms annihilating the kernel of the chosen combination.

Consequently the same decision holds for any two rational **affine quadratic polynomials** with a nontrivial real linear combination bounded below on all real space. In this statement the constant terms of the polynomials and the two target values are independent.

For comparison, [the earlier irrational example and zero-level proof](../../../research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/engines/E0-eid-category/two-quadratic-observation-frontier/sections/exposure.tex#L75-L117) use positivity of the homogenized equations including their targets. At the general levels here the values in the kernel directions can escape. We give a finite procedure based on changing the lattice basis along a real path.

If the combination is rational, choose a rational basis on the quotient by its kernel. The quotient lattice is discrete and a fixed value of a positive definite form bounds all its coordinates. For each possibility impose the linear conditions first and solve the one remaining affine quadratic equation by [ordinary quadratic decision and Smith reduction](../../../research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/Ramanujan-challenges/breakthrough-secant-real-s2/useful-tools-on-cubic/localdecision.tex#L19-L34). The same rule applies to a dependent pair. Choices of the combination preserving any given list of linear forms are semialgebraic conditions over $\mathbb Q$. A real algebraic choice therefore suffices.

### Why the irrational kernel is nondegenerate

After sign and order choices write the combination as $H=A-\lambda B\succeq0$, $\lambda$ irrational algebraic. Use the same letters for the symmetric matrices. Remove the rational common kernel by a unimodular basis, projecting the congruences and retaining a choice of lift. This projection is elementary by enumerating the allowed residue classes. All prescribed linear forms vanish on the discarded space. We now have
$$
             \ker A\cap\ker B=0,\qquad W=\ker H.
$$
There is no nonzero rational vector on which both quadratic values vanish. Such a vector $v$ would have $Hv=0$ by positivity, and $Av=\lambda Bv$ would give $Av=Bv=0$ by irrationality.

In fact $B$ restricts to a **nonsingular form on $W$**. Otherwise its radical there contains a nonzero vector $v$ over $\mathbb Q(\lambda)$, by linear algebra. In particular $B[v]=0$. Take an embedding sending $\lambda$ to a different conjugate $\mu$ and $v$ to $w$. Then
$$
                       Hw=(\mu-\lambda)Bw .
$$
If $\mu$ is real, $w$ is real and $B[w]=0$. If $\mu$ is nonreal, both $w^*Hw$ and $w^*Bw$ are real, so both vanish. In either case $w^*Hw=0$ and positivity gives $Hw=0$. Now $Aw=Bw=0$, a contradiction over $\mathbb C$ too.

Consequently there is an effective real algebraic direct sum
$$
                      \mathbb R^d=W\oplus W^{\perp_B}.
$$
The two summands are orthogonal for both forms. The second summand is positive definite for $H$. In a joint level the second component of a point is bounded, and the $B$-value of its first component is therefore bounded. All these bounds are effective by algebraic linear algebra.

### A bounded representative along a real path

On $W$ put $B$ in the form $\|u\|^2-\|v\|^2$. By a continuous path starting at the identity in its real isometry group, any vector of bounded $B$-value can be taken to one of effectively bounded length. Indeed on the plane of the two components use the matrix with diagonal $\cosh t$ and off-diagonal $-\sinh t$. For unequal positive lengths choose $\tanh t$ equal to the smaller divided by the larger, killing one component. For equal lengths both shrink by $e^{-t}$. A vanishing component requires no move. Extend by the identity on $W^{\perp_B}$.

Thus for any solution $x$ there is a path $g$ of determinant-one maps preserving $A,B$ and all the prescribed linear forms, starting at the identity and ending with $\|gx\|\le C$ for a computable $C$ independent of $x$.

Every lattice $g\mathbb Z^d$ on every such path has a common effective lower bound $\epsilon>0$ for nonzero lengths. For $0\ne v\in\mathbb Z^d$ at least one of $A[v],B[v]$ is nonzero, hence separated from zero by a fixed denominator. The same value at $gv$ is bounded above in absolute value by a fixed constant times $\|gv\|^2$.

Here are details making the resulting compactness effective. By Minkowski's second theorem, a determinant-one lattice with this lower bound has $d$ independent vectors of lengths at most
$$
                 R=2^d/(\operatorname{vol}(\mathbb B_d)\epsilon^{d-1}),
$$
where $\mathbb B_d$ is the Euclidean unit ball. In their coordinates the lattice contains $\mathbb Z^d$ with finite index, so it has a basis with entries of magnitude at most one. Indeed clear denominators by $m$, then a Hermite basis for the resulting sublattice containing $m\mathbb Z^d$ has diagonal entries at most $m$ and reduced off-diagonal entries of magnitude at most $m$. Thus there is a lattice basis of lengths at most $dR$. Take an integer $T>\max(1,dR)$.

### A finite graph for the change of basis

For $U\in\mathrm{GL}_d(\mathbb Z)$ record
$$
            U^t A U,\quad U^t B U,\quad (\ell U)_\ell,
                        \quad U\bmod m,                               \tag{3}
$$
where $m$ is now a common congruence modulus and $\ell$ runs through the prescribed linear forms. Whenever the columns of $gU$ have lengths less than $T$, these entries lie in an effective finite set. Indeed the form and row entries can be evaluated on $gU$ and have fixed rational denominators. Bound them by the corresponding operator norms times $T^2$ and $T$ respectively.

Start with $U=I$. From each record try all unimodular integer right multipliers with entries of magnitude at most $T^d$, keeping records within the stated bounds. Updates depend only on (3). For each new record save one actual matrix reaching it. The graph is finite.

To verify coverage, the sets along the path on which a given $gU$ has all columns shorter than $T$ form an open cover, including the identity basis at the start. Compactness and connectedness give a finite chain of overlaps to an endpoint basis. At any overlap the change of basis has entries at most $T^d$ by Cramer's rule and Hadamard's inequality. Therefore the endpoint record is reached. In that basis $x=Uz$ with integer $z$ satisfying
$$
                           |z_i|\le C T^{d-1},
$$
again by Cramer's rule applied to $gx$. Replacing $U$ by the saved basis of the same record preserves both values, the linear readings and the congruences. Testing the displayed finite box at every saved basis proves the decision.

In this irrational case, on the quotient by the common kernel the procedure even gives a finite union of orbits. For an edge with right multiplier $M$ from saved basis $U$ to record with saved basis $V$, the matrix $U M V^{-1}$ preserves all the forms and rows and is the identity modulo $m$. These finitely many matrices generate a group. Following an actual chain shows that its endpoint basis is a member of this group times the saved basis. Thus the successful finite tests give orbit representatives, allowing repetitions.

For the affine assertion homogenize in an extra variable $s$. If a combination is bounded below, add a sufficiently large rational constant to one input with the sign chosen to raise the combination to at least one, adjusting its target by the same constant. After homogenization the combination is at least $s^2$, by continuity also at $s=0$. The linear reading $s=1$ can be retained. All choices can be made by real quantifier elimination and rational search. This proves Theorem 2.

### A nonzero level with infinitely many points

For the [earlier example](../../../research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/engines/E0-eid-category/two-quadratic-observation-frontier/sections/exposure.tex#L88-L117) write $\rho=\sqrt2$ and
$$
 A=2ab+2c^2+d^2,\qquad B=a^2+b^2/2+2cd,\qquad
 M=\rho a+b,\quad N=\rho c+d .
$$
The semidefinite ray is generated by $A+\rho B=N^2+M^2/\rho$. To see that a nonzero level can be unbounded, take
$$
 u=3-2\rho,\qquad v=-2+2\rho,\qquad u^2+\rho v^2=1 .
$$
The substitution $(N,M)\mapsto(uN-vM,\rho vN+uM)$ acts integrally and preserves both rational forms by coefficient comparison. Iterate from $(1,0)$ in the $(N,M)$ coordinates. At the other real embedding the diagonal parameter is $3+2\sqrt2>1$ and the first component grows as a hyperbolic cosine. Thus the level $(A,B)=(1,0)$ is infinite, whereas the joint rational zero set is just the origin.

## The transverse case

We prove Theorem 1. Clear denominators so that $F,N$ are integral, and take $N\ne0$. The origin handles zero on the full lattice. By (1) every solution has
$$
                         |y|^3\le |N|/\delta                           \tag{4}
$$
when $y\ne0$.

First let $Q$ be indefinite and put $E=\ker y$. For equality suppose $Q|_E$ is indefinite. At every smooth point of its zero quadric in $E$ there are real points of $Q=0$ with both signs of $y$ arbitrarily close, by the implicit function theorem. Hence $F$ vanishes there by (1). The smooth real locus is Zariski dense in the quadric, in each component for a split binary form. Indeed split a real hyperbolic plane and solve linearly off its coordinate hyperplane, using both components in rank two. Thus $Q|_E$ divides $F|_E$. We obtain rational forms $A$ quadratic and $\ell$ linear with
$$
                              F=y A+\ell Q.
$$
The coefficients can be found by rational linear equations. For the inequality, whenever $Q|_E$ has a positive direction, the same two-sign argument on the open set $Q|_E>0$ gives $F=yA$ identically.

In both cases $A\ge\delta y^2$ on the chosen set, by continuity. For equality every point at $y=0$ is a limit of the smooth transverse points just used or is one of them. For the inequality, points where $Q=0$ are limits of interior points. We claim
$$
                    H=A-\lambda Q\succeq\delta y^2                  \tag{5}
$$
for some real $\lambda$, nonnegative for the inequality. To prove it let $D=A-\delta y^2$. For $Q[u]=1$, $Q[v]=-1$, rotate the pair in its two column positions. The sum of its $Q$-values remains zero, and at some angle both are zero by continuity. Then $D[u]+D[v]\ge0$ by invariance of this sum too. This separates the supremum of $D/Q$ on the negative side from the infimum on the positive side. Any intervening $\lambda$ works, and for the inequality the infimum is nonnegative. This proof also covers degenerate indefinite forms.

The zero-scale part is impossible at $N\ne0$. For each remaining integer $y$ in (4), prescribe that value and $A=N/y$. For equality take $Q=0$ in Theorem 2, with $y$ permitted by (5). For the inequality and $\lambda>0$, the possible values of $Q$ lie in a fixed denominator grid in $[0,(N/y)/\lambda]$ and can be enumerated. If $\lambda=0$, fixing $A$ bounds the lattice image modulo its rational kernel. On each resulting coset solve the single quadratic inequality $Q\ge0$ after the linear restrictions. This is elementary on a full lattice. A positive quadratic direction or nonzero linear drift on the kernel gives unboundedness above. Otherwise quotient by the kernel and search a bounded ellipsoid. This finishes the transverse cases in all ranks.

## The compact and linear cases

If the guard is the whole space or a rational linear space, restrict to it. Both signs of $y$ approach every point of its zero hyperplane within the space because $y$ is nontrivial on the space. Thus $F=yA$ on the space with $A\ge\delta y^2$ by continuity. Enumerating (4) leaves an ordinary quadratic decision. This treats every semidefinite $Q$.

Return to indefinite $Q$ and the remaining cases. For equality reverse the sign of $Q$ if necessary so that $Q|_E\le0$. In rational coordinates write this restriction as $-D(x)$ with $D$ positive definite and all other coordinates on $E$ in its radical. Completing the squares in $x$ leaves
$$
                  Q=-D(x)+y\big(\alpha y+L(v)\big).
$$
If $L=0$, indefiniteness implies $\alpha>0$. The enumerated $y$ bounds $x$ on either guard. For each such base the cubic is at most quadratic in the remaining free variables $v$. Indeed its pure cubic there must vanish by (1) on any fixed feasible real base with $y=1$, since either sign of a free direction is available. In particular at $y=0$, which forces $x=0$, the cubic vanishes. The nonzero cases reduce to ordinary quadratic decisions. Rational changes of coordinates preserve a full lattice in a fixed denominator grid, so bounded projections can be enumerated and the remaining lattice conditions imposed by Smith reduction.

## The parabolic case and the last rank

When $L\ne0$ take $t=\alpha y+L(v)$ as a coordinate. This is exactly (2), with $\dim x=\operatorname{rank}Q-2$. As before the cubic in the remaining free variables has no pure cubic term by (1). At $y=0$, $x=0$, the restriction of $F$ is therefore $t$ times a quadratic in $t$ and the free variables. Clear the fixed coordinate denominators and enumerate the signed divisors of the resulting nonzero integral target for the scaled $t$. Each choice leaves one quadratic decision.

For a fixed nonzero $y$ from (4), the guard is a single convex quadratic inequality or its boundary, with quadratic part of rank at most one if $\operatorname{rank}Q\le3$. Set $G=\operatorname{sgn}(y)F$. On the real feasible set $G\ge\delta|y|^3>0$. Skip unless $N$ has the sign of $y$. Impose
$$
                      G\equiv |N|\pmod{|N|+1}
$$
on the original integral coordinates by a finite list of residue classes. On each class after fixing $y$, apply the [one-square minimization theorem](../../09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/one-square.md#the-one-square-theorem), including its boundary version. Any feasible minimum at most $|N|$ must equal $|N|$ by positivity and the congruence. Conversely every solution supplies such a class. The linear case of a boundary just fixes another coordinate. This proves Theorem 1.

Thus the obstacle in (1) requires a scale tangent to the quadric after quotienting by its radical, with at least two independent square directions. The [determinant construction](scale-break.md#two-active-coordinates-and-rank-four) attains precisely this configuration. No lower bound on the rank needed without (1) follows from this argument.
