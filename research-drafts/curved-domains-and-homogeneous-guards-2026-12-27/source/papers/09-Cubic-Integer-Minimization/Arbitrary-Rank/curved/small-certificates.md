# Polynomial witnesses and sharp escape degree for a cubic above one square

Jason Gray and Nick Etz · 27 December 2026 · Research note with OpenAI Codex assistance

[One-square algorithm](one-square.md#the-one-square-theorem) · [Sharp computability threshold](../../../10-Signed-Cubic-Equations/gram/two-guard.md#the-result) · [Finite checks](check_small_certificates.py)

## Complexity with unrestricted dimension

Use binary rational data, with the dimension and coordinates explicit. Optimize a polynomial of degree at most three on a full rational lattice coset subject to **one** convex quadratic inequality of quadratic rank at most one. The boundary equation instead of the inequality is also allowed. In particular there can be any number of free coordinates. The problem includes an affine half-space.

**Theorem 1.** Write $n$ for dimension and $L$ for the input length.

* Every finite minimum has an attaining point with $\operatorname{poly}(L)$ bits. If the objective is unbounded below, an integral polynomial path in lattice coordinates of degree $O(n+1)$ with $\operatorname{poly}(L)$ bits certifies it. The linear order of the degree is sharp even on $t\ge x^2$ or $t=x^2$.
* Threshold and unboundedness below are each NP-complete. Boundedness below is coNP-complete. The exact minimum, with flags for infeasibility and unboundedness, is $\mathrm{FP}^{\mathrm{NP}}$-complete under polynomial-time metric reductions. An optimizer in the finite case can be found in $\mathrm{FP}^{\mathrm{NP}}$.

Here a path must be feasible for every sufficiently large positive integer parameter and have objective tending to minus infinity. An integer polynomial has integer coefficients. There is no requirement to remain in a bounded ball before the tail starts.

The [one-square proof](one-square.md#reduction-by-leading-coefficients) does not by itself give these bounds. Repeatedly clearing denominators after a succession of leading cancellations can give a very large estimate. Also, a separate residue refinement per coordinate would leave the depth of the arithmetic recursion uncontrolled. We select all the reduced vectors from linear spaces at the **original** height and round a whole group of equal degrees at once.

## A short basis from two filtrations

Let $H(j)$ be a rational polynomial symmetric $m$-by-$m$ matrix of degree at most a fixed $D$, positive semidefinite for all sufficiently large real $j$. Put
$$
              h(v)=\deg(v^t H v),\qquad h(\ker H)=-\infty.
$$
All degrees of nonzero squared lengths are nonnegative. Bit bounds in this section are polynomial in the explicit input length.

**Lemma 2.** There is a basis over $\mathbb Q[j]$ of $\mathbb Q[j]^m$ with polynomial bit size and coordinate degrees $O_D(m+1)$, consisting of a kernel basis and vectors $v_i$ of squared degrees $d_i\le D$. On the latter vectors the matrix
$$
           \left(j^{-(d_i+d_k)/2}v_i^t H v_k\right)_{ik}
$$
has positive definite limit. The basis can be found by rational linear algebra of polynomial size.

First forget the heights of the coefficients. The [leading cancellations](one-square.md#reduction-by-leading-coefficients) give such a basis of constant nonzero determinant, with $d_i\le D$. There are at most $(D+1)m$ replacements and each increases the greatest coordinate degree by at most $D$. Write $B=(D+1)^2(m+1)$. Within the kernel reduce the ordinary leading coefficient vectors to independence by the same elementary operation, aligning ordinary degrees this time. This never increases their greatest degree. Call this basis the reference basis. It has coordinate degrees at most $B$. For polynomial coefficients $a_i$ and any polynomial kernel vector $w$,
$$
              h\left(w+\sum_i a_i v_i\right)
                    =\max_{a_i\ne0}(d_i+2\deg a_i).               \tag{1}
$$
Indeed divide the quadratic expression by the corresponding highest power. The surviving leading coefficients see a positive definite principal submatrix. Ordinary degree obeys the analogous maximum rule on combinations of the reduced kernel basis.

We do not compute the reference basis. For $0\le e\le B$ form the space of polynomial kernel vectors of coordinate degree at most $e$ and take its image under evaluation at $j=0$. Extend a basis of the preceding image to the current one, remembering polynomial lifts. By the maximum rule this image is spanned by evaluations of the reference kernel vectors of ordinary degree at most $e$. Those evaluations are independent since the full reference basis has constant nonzero determinant. The chosen lifts therefore give a polynomial kernel basis. In reference coordinates the change is block triangular by degree and its diagonal blocks are constant and invertible.

Next, for $0\le e\le D$ use the spaces
$$
          \{v:\ \deg v\le B,\ h(v)\le e\}
$$
and their evaluations at zero **modulo the kernel image just found**. By (1) these images are spanned by precisely the corresponding reference columns with $d_i\le e$, modulo that image. Again extend evaluated bases and keep lifts. The change on the quotient is block triangular with invertible constant diagonal blocks, and an entry from degree $d_i$ in a new column of degree $e$ has degree at most $(e-d_i)/2$. The new scaled Gram matrix has positive definite limit too. In the scaled bases the change converges to a block triangular matrix with the same invertible diagonal blocks. This proves the basis requirements.

For the height assertion the kernel spaces use linear equations with the input coefficients. For the other spaces take a symmetric elimination over $\mathbb Q(j)$, writing
$$
                     v^t H v=\sum_i r_i(j) (L_i(j)v)^2.
$$
Use nonzero diagonal pivots, stopping on the zero matrix. These pivots are eventually positive by semidefiniteness, and a zero diagonal has zero row in the current Schur complement. The entries of the complements are ratios of bordered minors to pivot minors. Thus all $r_i$ and all rows $L_i$ have numerator and denominator degrees $O_D(m+1)$ and polynomial bit size by determinant bounds. In this sum of eventually nonnegative terms, $h(v)\le e$ holds exactly when each term has degree at infinity at most $e$. For $L_i=N_i/q_i$ with a common polynomial denominator for the row, this says
$$
                2\deg(N_i v)\le e-\deg_\infty r_i+2\deg q_i .
$$
It is a list of homogeneous linear equations on the coefficients of $v$. The rows can use the common minor denominators from elimination. Even multiplication of a polynomial number of these denominators would have polynomial cost here. All the spaces have polynomial-size descriptions. Compute a short rational basis for each by minors and select among their evaluations greedily, using the original lifts without changing them. This proves the bit bound. $\square$

## One integer parameter with short descriptions

Call data *short* if their binary length is polynomial in the original input length, including all coefficients when they are univariate polynomials. A root bound for any short polynomial is short by Cauchy's estimate. Such uniform bounds apply even to exponentially many different polynomials of the same size.

**Lemma 3.** Consider
$$
             v^t H(j)v+2b(j)^t v+c(j),\qquad
             j\in\mathbb Z_{\ge0},\quad v\in\mathbb Z^m.             \tag{2}
$$
The initial polynomial degrees are bounded by an absolute constant. There is a short minimizer if the minimum is finite, and otherwise a short polynomial path to minus infinity of degree $O(m+1)$. This permits rational lattice cosets and polynomial translations of bounded degree by substitution.

All principal minors are uniformly short. Thus if semidefiniteness fails at some nonnegative integer, it fails at a short one. On any short fibre a negative direction can be taken integral and short. Use Schur complements with diagonal pivots and nonsingular off-diagonal pairs when every remaining diagonal entry vanishes. A negative direction in a pivot block lifts by solving on the previous principal block, with coefficients bounded by minors. A nonzero linear drift on a rational kernel likewise has a short integral direction. Otherwise split the kernel by a short integral basis change, bound the positive definite coordinates by rounding the real center and using a determinant lower bound on the least eigenvalue, and set free coordinates to zero. Here and below one can use polynomial bit bounds for Smith and Hermite reduction with transformations, or split a rational subspace by independent short integer columns and retain finitely many translates using the determinant.

Apply Lemma 2 on the eventual semidefinite tail. Clear denominators by one integer, making a polynomial basis matrix $V(j)$ with constant determinant of short absolute value $M\ge1$. Its lattice contains $M\mathbb Z^m$ at every integer $j$. Substitute $v=r+V(j)z$ for each $r\in\{0,\ldots,M-1\}^m$. All resulting coefficients are short. The linear terms have degree $O_D(m+1)$ in the parameter and the quadratic entries have degree at most $D$ by Cauchy. A nonzero polynomial linear coefficient on a kernel coordinate gives an unbounded short fibre. Otherwise discard the kernel.

On the remaining coordinates, beyond a short threshold and with short positive $c_1,c_2$, we have
$$
       c_1\sum j^{d_i}z_i^2\le z^t G(j)z\le c_2\sum j^{d_i}z_i^2.   \tag{3}
$$
Take strict bounds for the limiting matrix by its trace and determinant. Apply the leading sign test to principal minors for both inequalities. They persist on every principal submatrix.

At a fixed parameter, round the real center $z_*(j)$ coordinatewise. The loss is at most $m c_2 j^{d_{\max}}$. By (3) every integer optimizer lies within $\sqrt{m c_2/c_1}$ of its center on **every coordinate of maximal degree at once**. Enumerate integral offsets from the floors within one more than this bound for the whole maximal group. Each center coordinate is a ratio of short polynomials obtained by minors. Its polynomial part has short coefficients by division. Indeed there are polynomially many steps, the denominator divides a common denominator times a power of the leading coefficient after clearing fractions, and the absolute values grow by at most a factor one plus the coefficient sum at each step. On classes modulo a common denominator the fractional part of the polynomial part is constant. A short cutoff makes the proper remainder smaller in absolute value than the reciprocal denominator and fixes its sign by polynomial comparisons. Each floor on a class is therefore a short polynomial.

Fix these choices and substitute. Keep the original parameter, carrying along a progression of allowed values. The remaining quadratic matrix is a principal submatrix, and the linear coefficient changes by a matrix of degree at most $D$ times the chosen polynomials. A center calculation adds $O_D(m+1)$ to the maximum degree of the linear input. There are at most $D+1$ **groups**, independent of dimension. Heights remain short, coordinate degrees are $O_D(m+1)$ and the product of progression moduli on one branch is short. The scalar expression is also short and of degree $O_D(m+1)$. All estimates have a common polynomial bound over the branches.

This finite collection covers some minimizer at each large parameter, with each candidate feasible on its own tail. We need no common modulus over different branches. Below the uniform cutoffs use the fixed-parameter argument. Above them, on each individual progression a short scalar polynomial is constant, eventually increasing or tends to minus infinity. Its derivative gives another short cutoff. Thus a finite minimum is attained at a short parameter. In the unbounded case one branch tends to minus infinity. Substitute an affine integer progression of short coefficients and refine at one admissible point by a multiple of the coefficient denominators to obtain integer polynomials in lattice coordinates. The degree bound persists. This proves Lemma 3. $\square$

## Keeping the second height under control

We give the bit estimates for the remaining steps of the [vertical argument](one-square.md#the-free-quadratic-form-above-a-parabola). Clearing the input denominators, substituting a lattice basis and splitting off one or two primitive linear forms take short data to short data. At quadratic rank zero we obtain the empty set, a full lattice, a hyperplane or a half-space. A cubic top on the free coordinates either vanishes or has a nonzero evaluation on the grid $\{0,1,2,3\}^n$, giving a line of escape after choosing the sign. The rest is Lemma 3 or a single quadratic. At rank one, if the linear part on the kernel vanishes, the squared coordinate is bounded by a short constant or the domain is empty. Treat each fibre in the same manner.

Otherwise the base takes the form $t\ge s(x)$ in integer coordinates, where the rounded $s$ is quadratic with positive leading coefficient $\sigma$ on each residue class of a short modulus. Indeed the original rational quadratic has constant fractional part on those classes. For the boundary use the integral classes alone. A pure free cubic again gives a line at a short feasible base. Thus the boundary is Lemma 3 on both tails in $x$. At an inequality the remaining quadratic matrix on the free variables is $tA+B(x)$ with $B$ affine. Use the following sequence, keeping all translates from the [two shears](one-square.md#moving-vertically-when-the-cubic-coefficient-vanishes).

1. If $A$ has a negative direction, fix a short $x$ and take a short $t$ large enough to see that direction. Failure of semidefiniteness at any endpoint is detected at a short one by principal minors in $x$. Both failures give lines. Otherwise split the kernel of $A$ and then the kernel of the constant semidefinite block there. A nonzero linear drift on the common kernel is detected on a short grid of base points. For example take three consecutive $x$ and three consecutive heights above all three endpoints for the degree-two coefficients.
2. All surviving positive blocks, denoted by $A$ on $w$ and $C$ on $u$ in the earlier argument, have short inverses and positive short lower bounds for their eigenvalues. A nonzero $t^2$ linear term on $u$ gives the quadratic escape $u=-t^2 C^{-1}d_u+O(1)$ at a fixed $x$ on a progression. Otherwise translate $w$ by $-t A^{-1}d_w$. All the data of [equation (3)](one-square.md#the-free-quadratic-form-above-a-parabola), including the modulus for the translates, are short. If the scalar cubic coefficient $a$ in $t$ is negative, hold the shifted free vector fixed in a residue class for a linear escape.
3. When $a=0$, a negative value of $b(x)-\ell_u(x)^t C^{-1}\ell_u(x)$ on the grid has a short witness by the univariate bound. Use the corresponding affine choice of $u$ in $t$ on a progression. Otherwise the remaining translations in the [vertical reduction](one-square.md#moving-vertically-when-the-cubic-coefficient-vanishes) involve only those same inverses and the coefficients just bounded. In its equation (4), when $b_0=0$, a negative slope has a short witness by ordinary quadratic minimization on the residue class or its short line evaluated beyond a root bound. If $b_0>0$, a negative leading coefficient $b_0\sigma+q_{02}$ gives the quadratic endpoint path with bounded shifted free coordinates. Otherwise the endpoint derivative is eventually positive by a univariate quadratic lower bound with short coefficients and leading coefficient at least $b_0\sigma$. In all remaining cases take the least allowed $t$ in the class, with only short exceptional $x$ to treat separately. The least $t$ is a quadratic plus a short periodic offset by clearing denominators. Apply Lemma 3 in $x$, or in $t$ for fixed exceptional $x$.
4. For $a>0$ first minimize at the endpoint. By Lemma 3 we have either a short escape or a short minimum $m_0$. In [the rescaling proof](one-square.md#comparing-two-heights-by-rescaling), the bound in (5) uses only $C^{-1}$, a rounding bound from its least eigenvalue, coefficient norms and $1/\sigma$. In (6) the two errors together are at most $K(1+\|V_w\|)/|x|$ with short $K$ once $s(x)\ge \sigma x^2/2$ and $|x|\ge1$. With $A\ge\alpha I$ on its block, taking $|x|\ge 4K/\min(a,\alpha)$ makes the bracket at least $a/2$, by $1+u\le2(1+u^2)$. Use $\alpha=1$ for an empty block. The rounding cost is at most $C_1 s$ with short $C_1$ by the trace estimate. A short cutoff makes $-C_1 s+(a/2)s^2>|m_0|$ and so excludes any improvement higher up by (7). Again only short $x$ remain.

All transformations of the base are affine or quadratic in one parameter on a branch, and free coordinates are recovered by affine substitutions. The number of such transformations outside Lemma 3 is bounded absolutely. A final progression clears denominators as in that lemma. This proves the asserted size and degree bounds.

## Complexity and a necessary degree

Substitution of a short path and a leading sign check verify unboundedness in polynomial time. If a threshold is attained in the unbounded case, a short point suffices as well. Apply the polynomial root bound after substitution to both feasibility and the threshold, and evaluate just beyond it. Infeasibility can be distinguished by an NP query because each nonempty domain has a short feasible point by the same base reductions. After clearing a common denominator of the objective, a finite minimum has polynomial bit size. Binary search with threshold queries finds it. A further bitwise search over short points, with the exact value imposed, finds an optimizer.

For hardness use a system of binary linear equations with an explicit binary variable per bit, and write $P$ for the sum of the squared residuals plus $\sum_i w_i(w_i-1)$ in all its variables. On the integer grid $P$ is nonnegative, vanishing exactly on the required solutions. This includes SUBSET SUM. Threshold zero for $P$, and unboundedness of $t(P-1)$ on either $t\ge x^2$ or $t=x^2$, detect exactly these solutions in their respective instances. In the latter test use $x\to\infty$ for a solution. Otherwise the cubic is nonnegative.

For the value reduction, simulate a polynomial-time computation with SAT queries by a Boolean circuit taking the guessed reply bits and witnesses for every guessed yes. Require correctness of its deterministic steps and the stated witnesses. Dummy queries can pad to a fixed length. Encode the circuit by binary linear equations. For instance an AND output $r$ on $u,v$ uses $r\le u,v$ and $r\ge u+v-1$ with binary slacks, and a NOT uses $r+u=1$. Lexicographically maximizing the feasible reply string puts a one at a query exactly when a satisfying witness exists given the previous replies. There is always an extension with later answers guessed no. The true transcript recovers the desired answer in polynomial time.

Let $J$ be the nonnegative place-value linear functional on the reply bits in order, with $h$ bits. Minimize
$$
                           2^{h+2} P-J .
$$
Away from binary solutions, $\max_i |w_i|\le1+P$ for integer $w$, hence $|J|\le 2^h(1+P)$ and the objective is strictly positive there. On solutions the minimum is the negative of the optimal transcript. This is one metric reduction. The objective is independent of the two extra base coordinates.

For the degree bound put $v_0=1$ and use the cubic
$$
        -x+\sum_{i=1}^m (v_i^2-2x v_i v_{i-1}+t v_{i-1}^2)
          =-x+\sum_{i=1}^m (v_i-xv_{i-1})^2
                         +(t-x^2)\sum_{i=1}^m v_{i-1}^2 .           \tag{4}
$$
On either domain, any escape has $x\to+\infty$ and $|v_i-xv_{i-1}|\le\sqrt x$ eventually. Induction gives $v_i/x^i\to1$ for each $i$. In particular on every polynomial escape $\deg v_m=m\deg x\ge m$. The path $x=j,\ t=j^2,\ v_i=j^i$ attains degree $m$ for $m\ge2$. This proves Theorem 1. $\square$

Replacing $-x$ in (4) by $(x-R)^2$ gives a unique minimum at $x=R,\ t=R^2,\ v_i=R^i$ for integral $R\ge2$. Even here the last coordinate needs order $m\log R$ bits.

## Application to the tangent rank-three guard

**Theorem 4.** With $Q=yt-x^2$ and either $Q=0$ or $Q\ge0$, deciding $F=N$ in integers for a homogeneous rational cubic subject to
$$
              yF\ge\delta y^4\quad\text{on the real guard},
                       \qquad\delta>0,                              \tag{5}
$$
is NP-complete. Every soluble instance has a short point, also on a full rational lattice coset for $N\ne0$. The lower bound need not be supplied. The test for whether (5) holds for some $\delta>0$ is in polynomial time. Hardness holds on the ordinary lattice at level one. Additional coordinates are unrestricted. A supplied rational equivalence of guards or fixed rational coordinate scaling works as well.

To check (5) restrict to $y=1$ by homogeneity. The pure cubic in the free variables must vanish since there are feasible real base points. Write the remaining expression minus $\delta$ as a quadratic in those variables. Nonnegativity at a base $(x,t)$ is equivalent to positive semidefiniteness of its homogenized matrix $M$, by passing to the limit at homogenizing coordinate zero. This is equivalent to all coefficients of $\det(zI+M)$ being nonnegative, since its roots are real and a polynomial with these signs cannot have a positive root. The coefficient lists are computable in polynomial time by interpolation or determinants, with degree $O(n+1)$ and short data in the fixed number of variables. Use fixed-dimensional real quantifier elimination in $\delta,x,t$ (Renegar, *On the computational complexity and geometry of the first-order theory of the reals*, Parts I–III). The resulting univariate sign tests in $\delta$ have polynomial degree and short coefficients. If a positive value works then all smaller positive ones do, hence some short positive rational works by a root bound at zero.

For $N\ne0$, clear denominators and use lattice coordinates. At nonzero scale, (5) bounds $|y|^3\le |N|/\delta$. Thus $y$ is short, since it lies on a short denominator grid. Impose its value by integer linear reduction. After clearing denominators let $G$ denote the integral objective given by the sign of $y$ times the scaled $F$, and $T$ the corresponding absolute target. Skip the wrong target sign. Fix the coordinate residues of a solution modulo $T+1$, which costs polynomially many bits. Throughout this class $G>0$ and $G\equiv T\bmod (T+1)$. Its minimum equals $T$ when a solution in the class exists. By Theorem 1 some such point is short, since the remaining constraint has quadratic rank at most one.

At $y=0$ one has $x=0$ and
$$
                        F(0,t,0,w)=t A(t,w)
$$
in the order $y,t,x,w$, for a quadratic form $A$, since the pure cubic in $w$ is zero. **This form is positive semidefinite.** For $t>0$ let $y\downarrow0$ and take $x=\sqrt{yt}$, keeping $w$ fixed. These are real boundary points, giving $t A(t,w)\ge0$. Homogeneity and continuity give the other half and its boundary. On the lattice both factors are on short denominator grids. Their nonzero product bounds $|t|$ by a short constant. Fix a possible $t$. Positive semidefiniteness bounds the image modulo the rational kernel of $A$ by the eigenvalue estimate, so a solution has a short representative by linear reduction, also respecting the fixed $t$ and the lattice coset. The ordinary zero target is attained at the origin.

For hardness take the SUBSET SUM penalty with $r$ bits and put
$$
       F=y^3+\frac y{r+1}
                  \left(\Big(\sum a_iw_i-b y\Big)^2
                                 +\sum_i w_i(w_i-y)\right).
$$
Inequality (5) holds with $\delta=3/4$ by completing squares. At one, necessarily $y=1$ and the binary equations hold. Conversely take $x=t=0$ at any solution. Clearing denominators gives integral hardness with moving target. $\square$

## Why transversality can have much longer witnesses

The [real sign decision](../../../10-Signed-Cubic-Equations/gram/scale-boundary.md#the-transverse-case) has a different size regime on a transverse cut. Even in fixed dimension with $yF\ge y^4$ throughout the inequality, a **rank-two** quadratic guard can need exponentially many bits for every point. For $k\ge1$, set
$$
 m=2^{k+2},\qquad
 Q=(mX+y)^2-2(mZ+my/2)^2,\qquad F=y^3+yQ .
$$
Use $Q\ge0$ and $F=2$. With $u=3+2\sqrt2$ write $u^j=a_j+b_j\sqrt2$. The minimum over integral solutions of $\max(|X|,|Z|,|y|)$ is exactly
$$
                              (a_{2^k}-1)/m .                       \tag{6}
$$
Its base-two logarithm is $2^k\log_2 u-k-3+o(1)$, on inputs of order $k$ bits.

Indeed $y=1$ and $Q=1$. The two arguments of the Pell equation are $(a,b)=\pm(a_j,b_j)$ for some integer $j$, by the fundamental positive norm-one unit. To recall the elementary reduction, after a sign and a power of $u$ the real value is in $[1,u)$, so $0\le b<2$, and only $b=0$ works there. For nonzero $j$,
$$
                        v_2(b_j)=1+v_2(j).
$$
For odd $j$ this follows modulo four by the binomial theorem and inversion. Doubling the index multiplies $b_j$ by $2a_j$ with $a_j$ odd. The condition $b\equiv m/2\bmod m$ thus forces $|j|\ge 2^k$. The first coordinate alone gives the lower bound in (6). At $j=2^k$, $a_j\equiv1\bmod 4$ by doubling, so $(a_j-1)(a_j+1)=2b_j^2$ gives $v_2(a_j-1)=2k+2$. Both congruences hold. The resulting positive $X$ dominates $|Z|$ and $1$, proving equality. This distinguishes the explicit witness question from decision with compressed integer data.

## Two positive definite bounds with a rank-one difference

**Theorem 5.** The size, degree and complexity conclusions of Theorem 1 also hold for the [two lower bounds](one-switch.md#the-sharp-distinction) $H\ge S_i(z)$ on the ordinary integer grid, with positive definite tops whose difference has rank at most one. At rank one, unboundedness is NP-complete even on examples tending to positive infinity on every feasible straight ray. In contrast the [fixed rank-two example](one-switch.md#two-squares-in-the-difference-suffice-for-hardness) has c.e.-complete unboundedness.

Here are the additional estimates needed for the upper bounds. All references to numbered equations in the next four paragraphs are to [the rank-one proof](one-switch.md#reductions-on-a-lattice).

* For [moving to the bottom](parallel.md#moving-to-the-bottom), the estimate $\|z\|\le C\sqrt H$ beyond a threshold uses short constants from the two positive eigenvalue bounds and the affine parts. A positive leading $H^3$ dominates the remaining $O(H^{5/2})$ with a short constant, so comparison with one short feasible value gives a short box. For negative slopes, negative quadratic directions and the sign of $D$ in (3), the short lines, minimizers and directions in Lemma 3 suffice. With positive coefficient of $H^2$ and $D\succeq0$, positivity of the endpoint derivative beyond a short ball follows from its positive definite top using the dominating bound. Within the ball optimize one variable. In the common-top case one can also replace the smaller bound's switch $\lambda x^2$ by zero in (4). On $\ker D$ test the leading cubic on the two half-spaces given by the linear part of the difference of bounds. A negative direction is short as justified below. On each surviving side the argument bounding the transverse coordinates in [the parallel proof](parallel.md#cutting-the-common-quartic-down-to-cubics) only requires distance to a half-space in the kernel, bounded by the positive part of its defining violation divided by the length of the projected normal when nonzero. The slices are cubics on half-spaces, already covered.
* To make explicit the sign test in the preceding paragraph, on a rational half-space through zero a homogeneous cubic nonnegative there must vanish on its boundary by oddness. Otherwise take a short negative evaluation on a kernel grid and perturb into the interior by a short rational step. If divisible by the defining linear form, only a quadratic sign remains. If the projected normal is zero, the leading cubic on the kernel is the same on the two sides since the endpoint difference has zero linear part there. A negative cubic then gives a ray on the actual side from any fixed short base. For nonzero projected normal a strict negative direction in the interior eventually lies on that side, starting from any short base on the grid.
* In the rank-one case the changes to (4) and (6) use rational kernels, completion of squares, translations and the minimum of two positive rational numbers. They preserve shortness, including the product grid steps, by minors. All sign tests in (4)–(8) use vanishing of a bounded-degree form or a quadratic sign on a rational space. A required simultaneous nonvanishing is handled by taking a grid for the product. A strictly negative short quadratic vector can be perturbed off a specified hyperplane by a short step using its short negative value and coefficient norms. Thus every failed test gives a short escape, with the bounded rounding into the grid made constant on a short progression. The largest displayed power before lifting to $H$ is four.
* For the [sublevel covering estimates](one-switch.md#covering-the-entire-sublevel), take $B$ to be one short value. All comparison constants are short by coefficient norms and least positive eigenvalue bounds. In (8) use a rational complement of $\ker R$ and the same eigenvalue bound on it. In the first two regions, after division by $N^2$, one obtains $c(|x|^2+\|v\|^2)\le C(1+|x|+\|v\|)+|B|$ with short $c,C>0$. In the last region one obtains $c(\|v\|^2+w)\le C(1+\|v\|)+|B|$. Hence all fixed coordinates, and the fixed differences when $w$ controls them, are short on their grids. The same comparison bounds the transverse variables and any required positive $h$ in (4) when its pure kernel cubic vanishes. For the elementary quadratic minimizations on either side of the parabola, grid offsets from the real center are bounded by the fixed ellipsoid estimate in Lemma 3. The remaining vertex, endpoint and sign tests are univariate with short coefficients. On a fixed difference use Lemma 3 after substituting the parabola. All remaining pieces are covered by Theorem 1. Lifting any returned path to the larger endpoint at most doubles its degree.

For the lower bounds use
$$
          \rho=1+\|z\|^2,\qquad H\ge\rho,\qquad H\ge\rho+x^2-t
$$
where $z$ includes $x,t$ and all free coordinates. Take either $J=t(P-1)$ or the chain (4) of this note. The coefficient of $t$ in $J$ is bounded above by $C\rho$ for a short positive integer $C$ computed from the coefficients. Put $t'=\max(t,x^2)$. Then
$$
        J(z)+(C+1)H(H-\rho)\ \ge\ J(z')+H(H-\rho)
$$
since $0\le t'-t\le H-\rho$. Equality with the original value is attained at $H=\rho$ on the original feasible set. Every feasible straight ray is vertical and the new objective grows there. The first choice gives NP-hard unboundedness. The second still needs escape paths of linear degree. Indeed $J(z')\ge-x$ and even one unit of slack $H-\rho$ precludes negative values. So every polynomial escape has $H=\rho$ and $t\ge x^2$ eventually. The chain forces $\deg H\ge2m$ because its sum of squares contains $v_m^2$. The same lift of the binary penalty and transcript objectives, independent of $t$, proves the threshold and value lower bounds. $\square$
