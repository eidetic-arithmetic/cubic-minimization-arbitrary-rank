# Signed quadratic costs on shifted integer windows

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The unboundedness question](../HANDOFF-2026-12-26.md#next-questions) · [Linear windows](../space/intervals.md#3-arbitrary-shift-lengths-on-a-graph-with-one-cycle-per-component) · [Quadratic equivalence](../../cubic-drift/identity.tex)

## 1. Two ways to use the result

**Theorem 1.** Minimize an integer quadratic on an integer box subject to integer linear equations. Count each signed binary power in an equation coefficient as one edge from that row to the corresponding variable. Count each signed binary power in a quadratic coefficient as one edge between its two variables, including a loop for a square. Parallel edges count separately. The linear part of the objective, the constant term, the equation targets and the interval endpoints can be arbitrary words with polynomial-space bit access. Shift exponents and bounds for word lengths are binary. The variables, rows and edges are listed explicitly.

If each connected component has at most one cycle, threshold takes deterministic polynomial space. One can also report infeasibility or read a specified bit of the value or of an attaining point. On tree components the powers may have arbitrary ordinary binary integer multipliers. Integer linear inequalities are allowed by adding unit slacks as leaves.

The result allows a negative or singular quadratic part. The shift lengths need have no common divisor or prescribed ratios. For example, rows forming a tree can be joined by a signed product between two variables of the tree. The cost can involve shifts unrelated to every shift on the path. The theorem concerns a representation of the quadratic test in [the reduction from cubic escape](../../cubic-drift/identity.tex). It gives a space upper bound on inputs admitting that representation with the stated restrictions.

The next statement applies to dense systems too. Use $S=2^s$ with $s\ge1$ binary. A short polynomial in $S$ has ordinary binary integer coefficients, polynomial degree and polynomial coefficient bit lengths. Let $P=\operatorname{diag}(2^{v_i})$ for arbitrary nonnegative binary exponents $v_i$. Write $y=Px$. Consider
$$
         A(S)y=b,\qquad
         f(x)=y^t H(S)y+2\ell^tx+c,                              \tag{1}
$$
with $A,H$ short polynomial matrices and $H$ symmetric. The original variables $x_i$ have integer interval bounds. As above, targets, linear terms, constants and endpoints have long-word access. Double the objective and threshold if needed to use symmetric integer data.

For each set of variable indices $J$, choose independent rows $B$ spanning the rows of $A_{*,J}$ at the given $S$. Use a nonsingular column minor $G$ of $B$ on all its rows. Set $g=\det G$, $d=|J|-\operatorname{rank}B$. In column order $B=[G\ F]$ put
$$
  Z=\binom{-\operatorname{adj}(G)F}{g I_d},\qquad
  D=\det\binom{B}{Z^t H_{JJ}} .                               \tag{2}
$$
For no rows take $g=1$, $Z=I$. Empty determinants are one. A set with $D=0$ for one choice has zero determinant for every choice, since this means degeneracy of the restricted form on $\ker B$.

**Theorem 2.** Suppose for each $J$ with nonzero $D$ a choice in (2) gives a determinant whose primitive polynomial, up to sign, is monic with every complex root in the closed unit disk. Then (1) has the conclusions of Theorem 1. More generally the following short remainders suffice on the long windows of a single branch retaining a global minimizer. On infeasible instances no branch is required. For a window of length $L=qs+r$, $0\le r<s$, require a short polynomial $C$ with
$$
                              S^q\equiv C(S)\pmod {|D|}.          \tag{3}
$$
Polynomial bounds for these descriptions may be supplied in unary. Different windows can use different choices. If all coordinates have polynomially many base-$S$ digits, and the shifts $v_i$ have polynomial quotients on division by $s$, no determinant condition is needed. In fact the short-coordinate case of §2 permits arbitrary $v_i$ for the quadratic and independently aligned linear rows.

The algorithm can enumerate the choices. Incorrect guesses generate only feasible candidates after the final check. Exhaustion without a candidate decides infeasibility under the hypotheses. An initially negative lower endpoint is handled by translation with the resulting change to the target and lower terms. Known bit bounds throughout may be exponential in a polynomial of the input size. Arithmetic on these words uses indexed bits and balanced operations as in [the space accounting](../../cubic-drift/flags.tex). In particular we need division and small-dimensional minors, with no long Euclidean iteration.

There are two steps. In §2 a gradient at one digit gives a modular equation on **that digit alone**, even when other digits are equally long and contribute arbitrarily large terms. In §3 the same observation on a long window leaves a small incoming error and a small outgoing quotient. Both are variables, so neither needs a short binary expansion.

## 2. A gradient determines its own interval

Suppose the unknowns have at most $S^{a}$ in absolute value for a polynomial $a$. Assign to each unknown an origin residue $r_i$ in $[0,s)$. Assume the following conditions.

* Each coefficient of each linear row is a sum of short integers times $2^e$, $0\le e\le as$ after increasing $a$ if needed. Each row has a residue $\rho$ with $e+\rho\equiv r_i\pmod s$ for every term on variable $i$.
* The coefficient on variables $i,j$ in the quadratic part is a sum of short integers times $2^e$ with $e\equiv r_i+r_j\pmod s$. These exponents can have arbitrary binary size within the word budget. All lists of terms have polynomial length.

**Lemma 3.** Under these conditions threshold and bit access to an optimizer take polynomial space. Arbitrary long linear terms remain allowed.

**Proof.** Translate to nonnegative variables. For the linear equations multiply each row by $2^\rho$. Display variable $i$ starting at its residue $r_i$, padding the end with zeros. Every occurrence now shifts this display by a nonnegative multiple of $s$. Cut all displays at all occurring residues and zero, repeated every $s$ places. Also cut at the end of each full period. Pad the displays through whole periods so there are only polynomially many cuts. Guess equality or the most significant differing digit at each bound. This leaves individual digit intervals. Guess the carries between cuts in each multiplied row. With the row target split into unsigned digits and a final signed quotient, each carry is bounded by one plus the sum of the absolute short multipliers in that row. This follows by induction from Euclidean division by the digit radix. At the last cut enforce the final quotient. Thus each remaining equation uses ordinary short coefficients on digits from one residue interval. All its right sides are fixed words once the carries are chosen.

Write the distinct cuts in a period as $0=r_1<\dots<r_h<r_{h+1}=s$. Put $P_i=2^{r_i}$ and $B_i=P_{i+1}/P_i$ in this paragraph and the rest of the proof of the lemma. Group **all** digits starting in residue $r_i$ in a vector $u_i$ with entries between $0$ and $B_i-1$. The block of the quadratic matrix joining groups $i,j$ now has the form
$$
                         P_i P_j \sum_k S^k M_{ij,k}.
$$
Indeed the exponent of each term has residue $r_i+r_j$ by the display rule. A common multiplication by a positive power of $S$ clears any negative $k$. Combine equal powers. The matrices $M_{ij,k}$ have short integer entries, $M_{ij,k}=M_{ji,k}^t$, and the total number of listed terms is polynomial. The $k$ need not be consecutive.

Fix a lexicographically first minimizer in the digit box with the chosen carries. Use a separate affine system of short integer rows for each group, initially its digit equations. The right sides can be long. Write $V$ for the kernel on group $i$, $m$ for the group dimension, $H_V$ for the maximum absolute primitive Plücker coordinate, and $u_*$ for the chosen group at the minimizer. If $V\ne0$, it has an integral spanning list of sup norm at most $H_V$ by a pivot chart. When a coordinate varying on $V$ lies within $H_V$ of a wall, guess the wall and short offset and fix that coordinate. Otherwise both signs of every listed vector are feasible moves on the group, keeping all other groups fixed. For each nonzero such $z$,
$$
        2|z^t(Qu+\ell)_i|\le z^tQ_{ii}z,\qquad z^tQ_{ii}z>0,    \tag{4}
$$
where $Q$ is the full digit matrix. A tie for both moves contradicts firstness. Consequently some $M_{ii,k}$ has nonzero restriction to $V\times V$. Use the largest such $k$.

Divide the derivative on the left of (4) by $P_i^2 S^k$. The right side after division is bounded by a short integer since the higher self terms vanish on $z,z$. The linear term contributes the known rational $\lambda=z^t\ell_i/(P_i^2 S^k)$. In the matrix contribution each digit from group $j$ at power $m'$ has multiplier, apart from the short row $z^t M_{ij,m'}$,
$$
                         2^{(m'-k)s+r_j-r_i}.
$$
If its start is strictly to the right of the start of interval $i$, this multiplier is an integer multiple of $B_i$. If its start is strictly to the left, its product with a digit smaller than $B_j$ has absolute value at most one. These claims follow from consecutiveness of the cuts, including at the period boundary. Equality of starts means $m'=k$ and $j=i$. Thus for an integer $a_z$,
$$
                   z^t M_{ii,k}u_*=
             \lfloor-\lambda\rfloor+B_i a_z+b_z,                \tag{5}
$$
where $b_z$ is an integer of polynomial bit length. The known floor can first be reduced modulo $B_i$ and $a_z$ adjusted accordingly. After this reduction $a_z$ also has polynomial bit length since the left side is bounded by a short multiplier times $B_i$. For example if $N$ bounds the total digit and term counts and $F\ge1$ bounds the absolute short entries, $4(N+1)^4 F(H_V+1)^2$ suffices for both short guesses after reduction. Higher powers on the same group are covered by the multiple-of-$B_i$ rule, whatever their affine values.

Impose (5) for the entire spanning list at once. The kernel becomes the radical of $M_{ii,k}$ on $V$. The [bordered determinant lemma](../../cubic-drift/radix.tex#L40-L67) gives
$$
          H_{\rm new}\le (2mF)^{2m}H_V .
$$
A coordinate cut does not increase this height. Initially pivot minors of the short equation rows bound $H_V$, so all heights retain polynomial bit length through at most $m$ changes. Compute each list from the short left sides by ordinary integer operations. No computed long right side enters the next list. The guesses for every group now determine a candidate by independent linear solves on the groups. Check the original bounds, equations and cost. The branch for a true minimizer retains it throughout. Comparing the candidates by bit access proves the lemma. $\square$

The modular observation is stronger than treating mixed terms as small errors. With two consecutive intervals the contribution from the later interval can exceed the entire current digit range. Its residue vanishes exactly. The argument would fail if a term could start strictly inside the current interval.

## 3. Eliminating a long interval with its cost

Translate $x$ to start at zero. Choose widths $w_i$ with $x_i<2^{w_i}$ throughout the box. Cut at zero and at every start $v_i$ and end $v_i+w_i$, and sort the cuts as $t_0<\dots<t_m$. On $[t_k,t_{k+1})$ write $L=t_{k+1}-t_k$, $W=2^L$ and let $z_k$ be the active digits in $[0,W-1]$. Inactive entries are zero. Thus $y=\sum_k2^{t_k} z_k$. As in [the linear window proof](../space/intervals.md#cutting-at-starts-and-ends) take branches for the box ends and use equations
$$
                A(S)z_k+c_k=b_k+W c_{k+1}.                     \tag{6}
$$
Here $b_k$ are the digits of the target, the first carry is zero, and the last is the signed quotient. Carries have absolute values bounded by one plus the largest row sum of absolute coefficients. They can have exponentially many bits.

For the proof fix a lexicographically first minimizing digit tuple on the correct branch. Let $F\ge2$ bound every absolute entry of $A,H$ and take $N\ge2$ bounding the total numbers of rows, variables and windows. Set $M=N!(F+1)^N$. Such bounds can be increased to powers of $S$ of polynomial exponent. Within a long window take as shallow the digits within distance $M'$ (defined below) of either endpoint of their individual interval. Guess which and on which side, retaining their offsets in $[0,M']$ as variables and enforcing the opposite bound. The other digits have index set $J$. Use (2) on them. Every column $u$ of $Z$, extended by zero elsewhere, is an integral move feasible in both signs with the carries unchanged, by the minor bound $M$.

Use the following larger cutoff for the shallow test and the offsets, retaining $M$ for the spanning vectors
$$
                       M'=N!(1+NFM)^N.
$$
If the matrix in (2) were singular a nonzero integral vector in its kernel of sup norm at most $M'$ would exist by pivot minors. It lies in $\ker B=\operatorname{im}Z$ and has quadratic value zero, contradicting (4) for these digit moves. This argument uses only that both moves are feasible and that the chosen point is first.

Write the contribution of the original linear term on window $k$ as $2\ell_k^t z_k$. In the derivative along $u$ divide by $2^{2t_k}$. Earlier windows together give a vector of entries below one in absolute value before applying $u^tH$, since their entire display is below $2^{t_k}$ in each coordinate. Later windows contribute an integer multiple of $W$. The remaining bound from (4) is at most $N^2FM^2$. Reducing $\lfloor-2^{-2t_k}u^t\ell_k\rfloor$ modulo $W$ to $d_u$ gives
$$
                       u^t H z_k=d_u+e_u+W h_u .               \tag{7}
$$
Both $e_u,h_u$ are integers of absolute value at most $4N^2 F(M+1)^2$, since the left side is bounded in modulus by $N^2 FM W$. This holds independently of all digits in the other windows. We use only the necessary condition (7) and check the cost on the resulting candidates.

Combine (7) and the independent rows of (6), move the shallow endpoints into the constant, and apply Cramer's rule. With $D$ as in (2), the result is
$$
              |D| z_{k,J}=d+E(S)a+W G_1(S)b'.                 \tag{8}
$$
Here $a$ consists of shallow offsets, the incoming carry and errors $e_u$. The vector $b'$ consists of the outgoing carry and quotients $h_u$. The fixed vector $d$ can be long. The matrices $E,G_1$ and the signed determinant are short polynomials by minor expansion. In particular the degree of a product is additive, and its coefficient sum norm is at most the product of the norms. A determinant adds at most a factorial factor. The same bounds hold after forming $Z$. Only a constant number of such matrix constructions occurs.

For clarity, retain a window without elimination whenever $L\le ps$, where $p$ is a sufficiently large polynomial in the dimensions, degrees and short bit lengths. All bounds on $a,b'$ are $S^{\rm poly}$. The terms on the left of each order comparison below, excluding the fixed constants and the factor $W$, have bounds of this form by the preceding minor estimates. Choose $p$ above the exponents of these bounds. No such choice depends on guessing the point. Small windows keep (6) and their original digits.

In long windows use (3) to impose divisibility in (8) by
$$
           E(S)a+2^r C(S)G_1(S)b'+|D|q'=(-d)\bmod |D|.         \tag{9}
$$
The integer quotient variables $q'$ have absolute bounds $S^{\rm poly}$ by direct summation. Verify (3) by division. In the monic case (3) follows from [the remainder estimate with content](../space/intervals.md#why-roots-on-the-unit-circle-suffice).

Substitute (8) into the unused equation rows and digit intervals and clear $|D|$. Each comparison becomes $L_0(a)+W L_1(b')\le d'$ with short polynomial rows and $|L_0|<W$. Put $d'=W d_1+d_0$, $0\le d_0<W$, and branch on $j=\lfloor L_0/W\rfloor\in\{-1,0\}$. Require either $L_1+j<d_1$, or $L_1+j=d_1$ and $L_0\le d_0+W j$. Thus each comparison now uses just one side of the cut. Equalities use both inequalities. Clip automatic and impossible comparisons by absolute bounds, then use bounded slacks. This treatment includes $J$ empty, with $D=1$.

Assign residue $t_k\bmod s$ to $a,q'$, to an uneliminated digit of window $k$, and to a slack for a comparison on that side. Assign $t_{k+1}\bmod s$ to $b'$ and its corresponding slacks. This is consistent at the carry shared by successive windows. The equations meet the first condition of Lemma 3. In (9) the shift is $r\equiv t_{k+1}-t_k\pmod s$. In a retained window (6) the analogous shift $L$ is at most $ps$.

Finally substitute (8) **in the original objective**, clearing the square of the product of the absolute determinants. Each nonconstant term in the expression for the original $y$ has the form $2^{t_k}$ times a short polynomial in $S$ times a variable of residue $t_k$, or $2^{t_{k+1}}$ times one of residue $t_{k+1}$. This holds because the $W$ in (8) changes the starting position exactly to the next cut. The same holds for uneliminated and shallow digits. Products of the polynomially many denominator factors still have polynomial degree and coefficient bit lengths. Hence every quadratic entry meets the second condition of Lemma 3, including when the difference of two cuts exceeds any polynomial in $s$. Linear terms and the constant have the required bit access. Lemma 3 gives candidates and their values. Recover eliminated digits by (8) and recheck feasibility and cost. All comparisons between candidates use recomputation with polynomial-length addresses and short branch descriptions. This proves Theorem 2.

## 4. Why one cycle suffices

For a component put a potential $p$ on every variable and equation vertex. On a tree solve $p_i+p_j=e_{ij}$ on every edge of exponent $e_{ij}$. A cycle of odd length, including a loop, determines a solution with all potentials integral or all half-integral. On an even cycle omit one edge. Its defect $e_{ij}-p_i-p_j$ is the alternating sum around the cycle, changing sign if the omitted edge moves one step. Choose it nonnegative, say $d_0$. Set $s=\max(1,d_0)$. With no omitted edge take $s=1$. Add $h$ to every variable potential and subtract $h$ from each row potential, choosing $h$ nonnegative integral or half-integral as appropriate so the new variable potentials $v_i$ and negatives $\rho_j$ of the new row potentials are nonnegative integers. Multiply each row by $2^{\rho_j}$ and the objective by $2^{2h}$. This gives (1), with the possible extra edge carrying $S$ and the others constant. The calculation uses binary addresses. Equations obtained from inequalities use one slack leaf, with explicit bounds from the original box.

For the given $B,J$ consider the symmetric matrix
$$
                  K=\begin{pmatrix} H_{JJ}&B^t\\ B&0\end{pmatrix}.
$$
If $d\ge1$, the determinant in (2) equals $\pm g^{d-1}\det K$. Indeed use the last $d$ columns $Z/g$ with the first $\operatorname{rank}B$ coordinate columns as a determinant-one change of basis. In these coordinates $B=[G\ 0]$ and the last restricted block is $H'=(Z/g)^t H_{JJ}(Z/g)$. Thus $\det K=\pm g^2\det H'$ and $D=g^{d+1}\det H'$. For $d=0$ just use $D=g$.

The bipartite graph of matrix entries of $K$ is contained in the bipartite double cover of the original graph. A loop provides a single diagonal edge. The double cover of a tree is a forest, and the double cover of a cycle consists of one or two cycles, with trees attached when present. Deleting rows and columns preserves the property of at most one cycle per component. This also applies to $G$. In a square minor each perfect matching supplies a monomial. Within a connected component any second matching can only toggle the unique alternating cycle. Thus a nonzero determinant is a product of signed monomials and binomials $\pm X^i\pm X^j$ up to integer content. These have monic primitive part up to sign and roots of modulus at most one. On tree components arbitrary short multipliers give constant polynomials. Theorem 2 applies. Components minimize independently, with objective values converted back to the original scale before summing. This proves Theorem 1.

## 5. What remains

In a general long window the same argument leaves only (9) without a short coefficient. The new determinant includes **the restricted Hessian**, even though no sign or rank assumption on that Hessian was needed. If $H=0$, nonsingularity forces $d=0$ and one recovers the linear elimination. A pivot $D=S-2$ with $q=2^n$ and $s=2^{2n}$ need not have a short remainder. Indeed a short polynomial $C$ would have $C(2)\equiv 2^q\pmod{S-2}$ while $|C(2)|\le 2^{\mathrm{poly}(n)}$. See [the original bare-shift obstruction](../space/intervals.md#exactly-where-a-long-word-is-still-required). The [next elimination](layers.md) handles some of these growing remainders. Arbitrary coefficients with arbitrary interacting shifts in the unrestricted cubic reduction remain outside these algorithms.

Run `leancap-run python3 -B check_windows.py` here. The [finite checks](check_windows.py) exercise 29 interior digit derivatives, 36 minima with a singular leading layer, 416 constrained stationarity determinants, 591 scalings of dense cross blocks, 45 three-window eliminations and 320 systems with growing remainders. The search and space bounds are paper proofs.
