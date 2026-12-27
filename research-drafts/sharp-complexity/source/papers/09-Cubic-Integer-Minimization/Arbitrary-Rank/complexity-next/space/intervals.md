# Eliminating long intervals in cubic unboundedness

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Unboundedness](../../cubic-drift/identity.tex) · [One bare shift](../../cubic-drift/shift.tex) · [Question 3](../../RESULTS-APPENDIX.md#q3-is-cubic-integer-unboundedness-pspace-complete)

In the bare-shift test, isolate the large variables whose distances from both walls are large. The corresponding columns are independent. Only the action of the shift **modulo a maximal minor of these columns** needs to pass between the two ends of a long interval. This gives a polynomial-space test under a condition on the linear equations alone. It permits the full matching of signed products. A second consequence is a polynomial-space algorithm for linear systems with arbitrary binary shifts and at most one cycle per component of the incidence graph.

## 1. The shifted system

Write $S=2^s$ and $T=S^K$ with $s,K\ge1$ binary. A short polynomial has explicit integer coefficients, with degree and coefficient bit lengths polynomial in the input length. Bounds on degrees, lengths and digit counts described as polynomial can instead be supplied in unary. Long integer constants have polynomial-space bit access and binary bit-length bounds as in [the quadratic equivalence](../../cubic-drift/identity.tex). Repeated bit calls use fresh workspace.

Consider linear equations
\[
                       A(S)z+B(S)x+T C(S)x=b.                    \tag{1}
\]
The matrices consist of short polynomials. The integer variables have individual closed intervals. The coordinates of $z$ can have arbitrary long endpoints. Each coordinate of $x$ lies between $-S^a$ and $S^a$, with $a$ polynomial. We may also impose one signed quadratic threshold on $x$, whose quadratic entries are short polynomials in $S,T$ and whose linear terms and constant are arbitrary long words. An integer inequality can use a unit slack when that slack meets the applicable interval requirement. A test with no objective uses the zero polynomial.

**Theorem 1.** For each independent column set $I$ of $A(S)$, suppose some square row minor $D$ on all those columns is nonzero and admits a short polynomial $P$ satisfying
\[
                            T\equiv P(S)\pmod {|D|}.              \tag{2}
\]
Then the test is in polynomial space. An algorithm given bounds for the short polynomials halts on every input. Every acceptance is valid even if the hypothesis fails. The hypothesis need only hold for one column set isolated by the proof on a successful instance.

In particular (2) holds if each such column set admits a minor whose determinant as a polynomial, after dividing by its integer content and choosing sign, is monic with all roots in the closed unit disk. The degrees, multiplicities and numbers of distinct factors can grow. The minor of order zero is one.

### Isolating the independent columns

Terms of the form $T C(S)x$ can be absorbed into $B(S)x$ when $K$ is polynomial. For large $K$ we will separate the ends of a long interval. All size cutoffs in the proof can be computed before choosing the point.

Let $r$ bound the dimensions, let $F\ge1$ bound all absolute evaluated entries of $A,B,C$ and put $H=r!(F+1)^r$ (use $r\ge1$). The bound $F$ can be a power $S^f$ with polynomial $f$. Every dependent column set of $A(S)$ has a nonzero integral kernel vector supported in the set with sup norm at most $H$. Use an independent sublist, one dependent column and pivot minors. A zero column uses a unit vector.

Fix a successful $x$. Among the feasible $z$ for that $x$ take the lexicographically first. Guess which $z$ coordinates are at distance at most $H$ from a wall, and on which side. Retain their offsets as **variables** in $[0,H]$ with the opposite bound imposed too. Absorb their endpoints into $b$. The remaining column set $I$ is independent, since a kernel vector as above would give two feasible moves and one would improve the tuple. The offsets can be included in $x$, increasing the polynomial exponent $a$ and adjoining zero rows and columns to the objective. We need only enforce the original bounds on the remaining coordinates.

Guess pivot rows, let $G=A_{J,I}(S)$ be their square matrix, $D=\det G\ne0$ and put $E=\operatorname{sgn}(D)\operatorname{adj}G$. Write $b',B',C'$ for the data after the substitutions. Then the candidate on the remaining coordinates is
\[
      |D|z_I= E b'_J-E B'_J x-T E C'_J x.                       \tag{3}
\]
Choose the sign by bit access. In particular the evaluated matrix $E$ has a short polynomial presentation. This follows by determinant expansion, since the degree is additive in the factors and the logarithm of the coefficient-sum norm of a product is subadditive. Exponentially many permutations can be enumerated with polynomial workspace. For $I$ empty simply retain the equations on $x$.

### Divisibility and the ordinary order

Integrality in (3) amounts to
\[
           E B'_J x+P(S)E C'_J x+|D|y=E b'_J\bmod |D|,           \tag{4}
\]
where the right side means the vector of least nonnegative remainders and $y$ is an unrestricted integer vector of quotients. Guess $P$ within the stated bounds and verify (2) using long-word division. A bound of $S^{\mathrm{poly}}$ on $|y_i|$ follows by adding the absolute bounds on the two products on the left and one. In particular (4) has short polynomial coefficients and polynomially many base-$S$ digits per variable.

Substitute (3) into every other row and the bounds on $z_I$, multiplying by $|D|$. Split equalities into pairs of weak inequalities. Each test has the form
\[
                         L(x)+T N(x)\le d                       \tag{5}
\]
with short polynomial rows in $S$ and long $d$. If $S^u$ bounds $|L(x)|$ on the box, absorb $T$ directly for $K\le u+1$. Otherwise $|L(x)|<T$. Write $d=T d_1+d_0$, $0\le d_0<T$. For the guessed sign of $L$ put $e=0$ when $L\ge0$ and $e=-1$ otherwise. Test the disjunction
\[
      N(x)+e<d_1,\qquad\text{or}\qquad
      N(x)+e=d_1,\quad L(x)\le d_0+Te .
\]
Only constants use long-word arithmetic. This is ordinary signed Euclidean division. A long positive or negative $d$ requires no bound relative to the box. When $K$ is small one may also take $P(X)=X^K$ throughout.

On each branch the remaining inequalities have short polynomial left sides in $S$ and variables with polynomially many digits. Compare each right side with a common absolute bound on the left sides to remove automatic rows and reject impossible ones. Convert the others to equations by slacks bounded by twice that bound.

### Deciding the remaining threshold

Penalize the sum of the squared integer row errors by a positive power of $S$ exceeding the maximum absolute value of the shifted objective on the box. Choose its exponent also greater than every exponent $i+Kj$ in the original quadratic coefficients $S^i T^j$. The absolute bound uses just the word lengths and the variable bounds. After translation all quadratic entries are sums of short integers times polynomially many powers of $S$, with binary exponents. The linear and constant parts still have long-word bit access.

For clarity, substitute polynomially many base-$S$ digits for each remaining variable. Handle arbitrary intervals by guessing the first digit differing from each endpoint, or equality. This leaves digit boxes and short matrix coefficients at powers of $S$. Sort the exponents and combine equal ones. The ratio of successive distinct weights is at least $S$ even when the degree in $S$ is large. Apply the [separated-weight algorithm](../../cubic-drift/radix.tex#L64-L135) with digit widths below $S$. It permits arbitrary signs, singular matrices and long linear terms. The chosen penalty preserves the original threshold exactly, since any violated equation contributes at least one before weighting. All guesses can be enumerated in polynomial space. This proves Theorem 1 under (2).

### Why roots on the unit circle suffice

Write a chosen determinant as $\pm cD_0(X)$ with $c>0$ an integer and $D_0$ monic of degree $d$ with roots $\alpha_i$ of modulus at most one, counted with multiplicities. Take $R(X)=X^K\bmod D_0(X)$ in $\mathbb Z[X]$. Its coefficients have polynomial bit length even for binary $K$.

Indeed the coefficients of $\prod_i(1-\alpha_i t)^{-1}$ through degree $K$ have modulus bounded by $\binom{K+d}{d}$ by expansion. They give the polynomial part at infinity of $X^K/D_0(X)$ after shifting by $X^{K-d}$. Subtracting its product with $D_0$ from $X^K$ bounds every remainder coefficient by $1+2^d\binom{K+d}{d}$. For $d=0$ take $R=0$. This calculation allows zero roots and repeated roots. Set
\[
      k=\left((S^K-R(S))/D_0(S)\right)\bmod c,
      \qquad P(X)=R(X)+kD_0(X).
\]
The quotient is integral and the final correction costs at most the bit length of $c$ per multiplier. Thus (2) holds, including for minors with nontrivial content. The algorithm needs no factorization or root finder. It can guess the short remainder and test the congruence. Alternatively repeated squaring modulo $D_0$ uses short coefficients by the same estimate for every intermediate exponent.

## 2. The bare shift and the remaining obstruction

In [the bare-shift theorem](../../cubic-drift/shift.tex#L13-L38), $s=K^2$ and $K=2^n$. All large variables lie below $T^2$, and all cost variables below $S$. The question is exactly feasibility of the rows at negative signed cost. A failed row costs at least $S^3$ while the entire signed sum has absolute value below $S^3$.

**Corollary 2.** Split each large variable into two base-$T$ digits. Impose $U_0=0$, $Y_1=0$ and $U_1=Y_0$ for $U-TY=0$ when both variables are large. A missing upper digit of a small variable is zero. For the ordinary coefficient rows on the large variables write $F(S)$ for their matrix. Form the matrix on the large digits by using two copies of $F(S)$, imposing the displayed identifications and removing the forced zeros. A digit identified with a small variable can be removed too. If this matrix satisfies the minor condition in Theorem 1, the signed test takes polynomial space. The same holds with no signed products. One can replace the matching by an arbitrary signed quadratic on the small variables when exact row feasibility is required.

**Proof.** The ordinary coefficient rows have the form
\[
                 F(S)(z_0+Tz_1)+H(S)x=d .
\]
Introduce a signed integral carry $c$ and write
\[
              F(S)z_0+H(S)x-Tc=d,\qquad F(S)z_1+c=0.
\]
The first equality bounds $|c|$ by a power of $S$ of polynomial exponent, since every $z_0<T$, $x<S$ and $d$ is short. Treat $c$ as small. The identification in the statement is valid by digit uniqueness, and the resulting system has form (1). Apply Theorem 1. $\square$

More generally, for any polynomial list of row shifts by powers of $T$ and polynomially many $T$-digits per variable, expand rows by ordinary convolution. Guess first differing digits for the bounds and include one carry per adjacent pair of places in a row. Each carry is bounded by the sum of the absolute short coefficients times the number of terms plus one, by induction after dividing by $T$. The constant terms can first be split into digits, retaining a final signed quotient. This gives (1) with the matrix on the large digits equal to the convolution matrix. Small variables initially above $T$ may be split into digits as well. If $K$ is larger than their digit bound in $S$ no split is needed, and if $K$ is smaller the entire system already has polynomially many base-$S$ digits.

### A checkable graph condition

Use the bipartite graph of rows and columns of the digit matrix, with one edge for each nonzero monomial $\pm S^j$. Parallel edges are allowed. If each connected component has at most one cycle, the spectral condition in Theorem 1 holds. In a square submatrix every nonzero determinant term is a perfect matching. Two matchings differ on disjoint alternating cycles. In a connected graph with at most one cycle there are at most two matchings, since toggling that cycle is the only possible change. Each nonvanishing determinant is therefore a product, up to sign and integer content, of monomials and binomials $X^i\pm X^j$. This applies after deleting rows and columns, and nonzero evaluation guarantees a nonzero polynomial.

Thus a forest of ordinary incidence rows, with one pair of variables identified across its two copies in the digit matrix, is covered. In particular the private-leaf path of [the path construction](../../../../../research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/Ramanujan-challenges/breakthrough-secant-real-s2/useful-tools-on-cubic/six-tools/04-space.md#412-a-sharp-obstruction-at-the-third-layer) with a **bare** common-radix shift $T=S^K$ is covered. A multiplier carrying an arbitrary extra low word need not have this presentation.

### Exactly where a long word is still required

Without (2), keep the integer word $T\bmod |D|$ in (4). Everything else in the proof still goes through up to the final separated-weight call. Thus, on any branch, the only additional long multiplier needed in the **constraint matrix** is this one remainder, shared across all divisibility rows. This gives a necessary test for a failure of the short-polynomial method. Every possible pivot choice for the selected columns must leave a remainder without a short presentation.

The [shift simulation](../../cubic-drift/shift.tex#L60-L131) uses factors $S^{Lp}-2^L$. Their nonzero complex roots have modulus $2^{1/p}>1$. The failure can be seen at the level of a single factor. For instance take $D=S-2$, $s=K^2$ and $K=2^n$. Then $S^K\equiv 2^K\bmod D$. If a short $P$ worked, $P(2)\equiv 2^K\bmod D$. But $|P(2)|\le 2^{\mathrm{poly}(n)}$ whereas $2^K$ exceeds that bound and is less than $D/2$ for large $n$. This rules out (2) for this pivot. It says nothing about other algorithms or alternative pivots.

## 3. Arbitrary shift lengths on a graph with one cycle per component

The next result uses no externally prescribed radix. In a linear system with integral box bounds take each nonzero entry to be a signed power of two with binary exponent. We allow a sum of such terms as parallel edges of the incidence graph. Constants and endpoints still have arbitrary bit access. Each row of inequalities can first use a positive unit slack with bounds from the box, adding a leaf.

**Theorem 3.** Linear integer feasibility in this model takes polynomial space whenever each component of the incidence graph has at most one cycle. The number of components, shifts, variables and rows can all grow. On a forest even an arbitrary ordinary short integer can multiply each power of two.

### Aligning all but one edge

Solve each component separately. On a spanning tree with exponents $e_{ij}$ choose integer row and variable shifts $\rho_i,v_j$ so that
\[
                         e_{ij}+\rho_i=v_j .
\]
The equations determine the shifts up to a common translation. For the remaining edge put $d=e_{ij}+\rho_i-v_j$. If $d<0$, one may instead choose a tree omitting the neighboring cycle edge. Indeed the signed alternating sum of exponents around the cycle reverses sign when the omitted edge moves one step. In a two-edge cycle simply exchange the omitted edge. Thus take $d\ge0$. Translate to make all shifts nonnegative. They have polynomially many bits. Set $s=\max(1,d)$ and $S=2^s$.

Translate variables by their lower endpoints and multiply row $i$ by $2^{\rho_i}$. This gives
\[
                      \sum_j A_{ij}(S)2^{v_j}x_j=b_i,
                \qquad 0\le x_j\le U_j.                        \tag{6}
\]
Every tree contribution is constant. The extra edge contributes $\pm S$ if $d>0$ and a constant if $d=0$. Every nonzero maximal pivot minor on any independent set has the spectral property of Theorem 1 by the matching argument. For forests all minors are constants whatever the original short multipliers were.

### Cutting at starts and ends

Take enough binary digits for each $x_j$, say $w_j$ with $U_j<2^{w_j}$. Sort $0$, the starts $v_j$ and the ends $v_j+w_j$. Place these distinct cuts at $0=t_0<\cdots<t_m$. Empty instances are immediate. On an interval $[t_k,t_{k+1})$ of length $L$, each active variable contributes a digit in $[0,2^L-1]$. Choose the first differing digit from the top for each upper bound, or equality, giving an interval restriction for each individual digit. Numbering digits within a variable from the bottom refers to the cuts on its own window. Write $A_k$ for the active columns, $z_k$ for those digits and $b_k$ for the length-$L$ word of $b$ on the interval, using Euclidean remainders even for negative $b$. The exact system on the intervals is
\[
                     A_k(S) z_k +c_k=b_k+2^L c_{k+1}.            \tag{7}
\]
Here $c_0=0$ and $c_m=\lfloor b/2^{t_m}\rfloor$ componentwise. Summation proves sufficiency. Reduction modulo successive powers of two proves necessity. Every carry has absolute value at most $1+\max_i\sum_j |A_{ij}(S)|$ by induction, using $|b_k|\le 2^L-1$.

Each carry thus has polynomially many base-$S$ digits. On an interval with $L$ at most a sufficiently large polynomial times $s$, retain (7) as it stands. On longer intervals choose the lexicographically first feasible digit tuple with its two carries fixed. Guess the near-wall digits and retain their offsets of size at most $H$ exactly as in Theorem 1. The independent remaining columns have a nonzero pivot determinant $\pm cD_0(S)$. Use (3)–(5) on this interval, with $2^L$ in place of $T$. The absolute bound on every unshifted linear form is $S^{\mathrm{poly}}$, independently of $L$, so choose the cutoff above its bit length.

There is one modification at (4). Put $L=qs+r$, $0\le r<s$. The proof for monic polynomials gives a short $P$ with
\[
                    2^L\equiv 2^r P(S)\pmod {|cD_0(S)|}.        \tag{8}
\]
The factor $2^r$ stays attached to the outgoing carry. The other terms involve only unshifted polynomials in $S$. The comparisons (5) separate the carries into different inequalities. Thus after processing every interval all variables have $O(\mathrm{poly}\cdot s)$ bits, including the quotients from (4). The same is true for inequality slacks after removing automatic comparisons and rejecting impossible ones. Right sides may still use bit access.

### Joining the intervals without expanding a digit

Assign to a variable the residue modulo $s$ of the start of its interval, using $t_k$ for $c_k$. Offsets, quotients and digit variables introduced within interval $k$ have residue $t_k$. Each equation has a row residue too. In (7) and the divisibility equations use $t_k$ for the row. In a separated comparison use the residue of the carry or other variables present. A slack has the residue of its row. For each coefficient term $a 2^e$ with short $a$, variable residue $v$ and row residue $\rho$, we now have
\[
                              e+\rho\equiv v\pmod s.             \tag{9}
\]
The assertion for the outgoing carry is exactly $r\equiv t_{k+1}-t_k\pmod s$. All exponents left in coefficient terms are $O(\mathrm{poly}\cdot s)$.

Translate each bounded variable to be nonnegative. Multiply every row by $2^\rho$ using residues in $[0,s)$. Display the digits of each variable starting at its residue $v$, padding its length to a multiple of $s$. Every occurrence is now translated from this display by a nonnegative multiple of $s$. In all displays and rows make cuts at every occurring residue and at zero, repeated every $s$ positions up to the maximum length. There are only polynomially many cuts. The same cuts on repeated occurrences of one variable correspond by (9). Guess first differing digits at the bounds and impose the resulting individual intervals.

In the rows guess all carries across the cuts. They have polynomial bit length because the coefficients on the aligned digits are short integers. The induction for (7) applies with the sum of absolute values of these integers, and the final signed quotient is checked too. What remains is a linear system with ordinary short coefficients, polynomially many variables, long endpoints and long right sides. To decide it take a first solution, guess its near-wall coordinates and offsets up to the ordinary short minor bound $H$, and solve for the independent remaining coordinates by Cramer's rule. The offsets now have polynomial **bit length**, so the guesses are short. Check integrality, bounds and all rows by indexed arithmetic. This proves Theorem 3.

The same proof works for (6) with arbitrary short polynomial matrices satisfying the minor condition and arbitrary nonnegative shifts $v_j$. In that generalization the polynomial degrees, the number of variable windows and the number of endpoints stay explicit. There is no bound on the ratios of different nonzero shift lengths.

## 4. What the algorithms decide

The tests above impose exact rows and allow either the signed threshold of Theorem 1 or no cost in Theorem 3. They also decide a positive definite penalty threshold when its elementary size bounds make success equivalent to row feasibility, as in [the linear corollary](../../cubic-drift/shift.tex#L183-L201). They give no general reduction of signed quadratic threshold to linear feasibility. The [centered residue equivalence](../../cubic-drift/centered.tex) remains a distinct route for arbitrary signs. Even the positive definite problem in [the compressed linear equivalence](../../cubic-drift/flags.tex) allows many interacting cycles and arbitrary remainder words.

Run `leancap-run python3 -B check_intervals.py` in this directory. [The finite checks](check_intervals.py) cover 721 polynomial remainders, 58,500 signed comparisons, 3,200 eliminations compared with enumeration and 3,856 carry systems. They include repeated and zero roots, nontrivial integer content and negative signed targets. The space bounds and the isolation arguments are paper proofs.
