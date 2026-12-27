# Several powers in a stationarity calculation

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Signed windows](windows.md) · [Two scales](../../cubic-drift/twoscales.tex) · [A growing remainder](../space/intervals.md#exactly-where-a-long-word-is-still-required)

The short-remainder method extends to quadratic costs on the long digits themselves. One can then eliminate a second time when the first remainders have a common smaller radix. Section 4 gives an unconditional application with simultaneously many large remainders, dense matrices and arbitrary signs.

## 1. The determinant to use

Let $S=2^s$, $T=S^K$, $s,K\ge1$ binary. A short polynomial has integer coefficients, with degree and coefficient lengths bounded by a polynomial in the description length. Use the [bit conventions of the window theorem](windows.md#1-two-ways-to-use-the-result). Take integer variables $z$ in individual intervals within $[0,T-1]$ and $x$ in intervals within $[-S^a,S^a]$ for a polynomial $a$. Allow
$$
                     A(S)z+B(S)x+T C(S)x=b                    \tag{1}
$$
and a quadratic objective with arbitrary long linear terms and constant, whose symmetric quadratic matrix is
$$
                       \sum_{j\in I} T^j Q_j(S).               \tag{2}
$$
All matrices here are short polynomials, the list $I$ has polynomial size, and its nonnegative exponents are binary within the word budget. In particular the powers can be sparse. Use polynomial bounds for the sizes stated below, or supply them in unary.

For a subset $J$ of $z$ coordinates, start with a row basis $B_0$ from $A_{*,J}$. Work down the exponents in (2), beginning with $V=\ker B_0$. At power $j$, write $F=(Q_j)_{JJ}$. Take a spanning list $u$ of $V$ with short polynomial entries. Append to $B_0$ and the previous rows as many independent new rows $u^t F$ as possible. Replace $V$ by the kernel of all rows so far, equivalently the radical of $F$ restricted to the previous $V$. Stop if the kernel is zero. In this case denote the determinant of the square row matrix by $D(S)$. The list may be chosen as in §2. Any short polynomial spanning lists with the stated properties work. Selection and independence refer to evaluation at $S$.

**Theorem 1.** Suppose for each $J$ on which the final kernel is zero, some such choice has
$$
                         T\equiv R(S)\pmod {|D(S)|}           \tag{3}
$$
for a short polynomial $R$. Then threshold for (1)–(2) and bit access to an optimizer take polynomial space. The condition holds, in particular, for monic primitive determinants up to sign having all roots in the closed unit disk. On feasible instances it suffices to have (3) on one branch retaining a global minimizer. On infeasible instances no branch is required. Without (3) there is still an elimination leaving variables bounded by $S^{\rm poly}$. Among *linear* coefficients the only additional long multiplier is $T\bmod |D(S)|$ in the divisibility equations. The quadratic matrix still uses a polynomial list of binary powers of $S$ with ordinary short integer coefficients.

When (2) uses a single power the determinant is just the one from the window argument for an appropriate basis. The point of the list is that the derivative of every layer can be used even after a singular layer. No mixed derivative from a higher layer needs to vanish off the current subspace.

## 2. Polynomial spanning lists

Here is the polynomial version of [the bordered minor bound](../../cubic-drift/radix.tex#L40-L67). Work first over $\mathbb Q(X)$ with primitive Plücker vectors, clearing denominators and dividing out the common factors in $\mathbb Z[X]$, including integer content. For such a vector $p$ put $d(p)=\max\deg p_I$ and $h(p)=\log_2\max_I\|p_I\|_1$, where the norm is the sum of absolute coefficients. For a zero space use $p=1$. The initial kernel has polynomial bounds by the maximal minors of independent rows. Removing a common factor preserves the degree bound and increases the logarithmic bound by at most the original degree, by the factor estimate below.

For one radical step in ambient dimension $n$ let $p,p'$ describe the incoming and outgoing subspaces of dimensions $k$ and $l$. Take a matrix $U$ over $\mathbb Q(X)$ with wedge exactly $p$. For each pair of coordinate selections $E_I,E_J$ of size $l$ form
$$
       L_{IJ}=\det\begin{pmatrix}
                 U^t F U & U^t E_J^t\\ E_I U & 0
               \end{pmatrix}.
$$
Cauchy–Binet, factoring through $\operatorname{diag}(U,I_l)$ on both sides, gives entries in $\mathbb Z[X]$, with
$$
  d(L)\le2d(p)+2n d(F),\qquad
  h(L)\le2h(p)+2n+\log_2((2n)!)+2n\log_2 C ,
$$
where $C\ge1$ bounds the coefficient norms in $F$, and $d(F)$ bounds its degrees. Choosing the last $l$ basis columns in the radical gives $L=c p'(p')^t$ with $c\ne0$. Indeed the determinant then factors into the nonsingular block determinant times the two selected minors on the radical and a common sign, with a common factor from the basis change. Since the products $p'_I p'_J$ have no common irreducible factor, $c$ belongs to $\mathbb Z[X]$.

For a nonzero integer polynomial $f=a\prod (X-\alpha)$ put $M(f)=|a|\prod\max(1,|\alpha|)$. This quantity is multiplicative, at least one, and
$$
                      M(f)\le\|f\|_1\le2^{\deg f}M(f).
$$
The upper bound follows by expansion. The lower follows by taking the geometric mean on the unit circle, using the elementary mean of $\log|e^{it}-\alpha|$, namely $\log\max(1,|\alpha|)$, by the power series for $\log(1-z)$ and a radial limit. Apply these inequalities to the diagonal entries of $L$ to get
$$
                 d(p')\le d(p)+n d(F),\qquad
                 h(p')\le d(p')+h(L)/2.
$$
Thus the increases are additive and polynomial through all steps. On any nonzero chart the columns obtained by replacing one pivot index at a time in $p$ have these same bounds and span the space, after using the pivot minor as the common denominator and clearing it.

For specialization choose a polynomial upper bound on all these heights and the heights of the minors testing independence, by the displayed recurrences and determinant expansion. If $S$ exceeds twice the resulting coefficient norm bound, every nonzero polynomial in these tests evaluates to a nonzero integer by leading-term dominance. Thus all chart and rank choices at the generic point specialize. Otherwise $S$ itself has polynomial bit length. Use the ordinary integer bordered minor bound directly after evaluation, treating the resulting spanning lists as constant polynomials. This proves existence with uniform bounds. The algorithm may simply guess the lists and check the evaluated ranks, kernels and spanning conditions, without constructing all exterior coordinates. If a kernel remains at the end it too has an integral spanning list of the same bounded type.

## 3. Proof of Theorem 1

If $K$ is polynomially bounded by the cutoff used below, absorb $T$ into $S$ in (1). All variables then have polynomially many base-$S$ digits, and [Lemma 3 of the window proof](windows.md#2-a-gradient-determines-its-own-interval) applies with all origins zero, since even sparse $T^j$ become $S^{Kj}$.

Otherwise take the first minimizer and keep $x$ fixed for the following moves. Choose a power $S^p$ bounding the absolute entries of every spanning list used, including a final kernel list if needed. Guess the $z$ coordinates within $S^p$ of a wall and retain their offsets as small variables, with the opposite bound imposed. Write $J$ for the remaining coordinates. All spanning vectors on $J$, extended by zero, give two feasible signs. If the final kernel were nonzero a nonzero final vector would have zero quadratic value at every layer, contradicting firstness. Choose a determinant from §1.

Consider a selected vector $u$ at layer $j$. Divide its derivative inequality by $T^j$. The right side is bounded by $S^{\rm poly}$ since each higher layer vanishes on $u,u$. On the left the higher contributions to the matrix gradient are integral multiples of $T$, even when they do not vanish. Lower contributions are bounded by $S^{\rm poly}$ since each $z$ digit is less than $T$ and the $x$ coordinates are small. With $w=(z,x)$ and the linear term written as $2\ell^tw$, obtain
$$
   u^tQ_j w=d_u+e_u+T h_u,\qquad
   d_u=\lfloor-u^t\ell/T^j\rfloor\bmod T,                       \tag{4}
$$
where $u$ is extended by zeros. The integer $e_u$ has absolute value at most $S^{\rm poly}$. So does $h_u$ because the left side is bounded by $T S^{\rm poly}$. All these estimates follow, for example, by multiplying the number of terms times the square of the dimension times bounds on entries of $Q_j$ and $(1+\|u\|_\infty)^2(1+S^a)$, then adding two. This uses the sum of a geometric series or one bound per listed term.

Use the selected equations (1) and (4) to solve for $z_J$. After substitution of the shallow endpoints and multiplication by the signed adjugate,
$$
                          |D|z_J=d+E(S)y+T F_1(S)y .           \tag{5}
$$
The variables $y$ comprise $x$, shallow offsets, errors and quotients, all bounded by $S^{\rm poly}$. The entries of $E,F_1$ are short polynomials. Here $D$ is precisely the determinant of §1. The earlier layers were removed modulo $T$ in (4), so no power of $T$ entered its rows.

Impose divisibility using $T\bmod |D|$ in (5), keeping one small quotient per row after first reducing the constant, as in [equation (9) of the window proof](windows.md#3-eliminating-a-long-interval-with-its-cost). For order constraints and remaining equations separate $L_0(y)+T L_1(y)\le d'$ by Euclidean division, since $|L_0(y)|<T$ once $K$ exceeds a computable polynomial from the entry and minor bounds. This defines the earlier cutoff. The new inequality slacks are small after clipping. Substitution of (5) into the objective and multiplication by $D^2$ gives the asserted sparse quadratic description including the original $T^j$ factors. If (3) holds, [Lemma 3](windows.md#2-a-gradient-determines-its-own-interval) with all origins zero applies. The long linear and constant terms cause no problem. Reconstruct the digits, check and compare candidates. The algorithm uses polynomial space and proves the theorem. $\square$

**A second elimination.** Suppose instead $S=U^h$ with $U$ a power of two and the first remainder in (3) given by a short polynomial in $S,U$. The small variables in (5) now have polynomially many base-$S$ digits. The remaining rows have short polynomial coefficients in $S,U$. Expand their variables in base $S$, choosing interval branches, and convolve each row with the polynomial in $S$. Carries between adjacent powers of $S$ have size $U^{\rm poly}$ by taking the sum of the absolute coefficients in $U$ plus one. Split off the fixed target's final quotient as well. The resulting equations have form (1) with $(S,T)$ replaced by $(U,S)$, the digits as $z$ and the carries as $x$. The cost still has form (2) because digit substitution adds powers of $S$ to the existing binary addresses. Thus (3) at this second step suffices. The same argument works for a fixed number of successive eliminations with supplied polynomial description bounds. A repeated polynomial blowup for an unbounded number of transformations would require a separate estimate.

## 4. Dense systems with a growing remainder

Let $K=2^n$, $n\ge1$ unary, $U=2^K$, $S=U^K$, $T=S^K$. Thus $S,T$ are precisely the two [bare shifts](../../cubic-drift/shift.tex#L13-L38). The following application needs no determinant promise.

**Corollary 2.** Let $0\le x_i,y_j<S$ with arbitrary subintervals. Use ordinary short integer matrices $A,B,F$, with $A,B$ having the same number of rows. Impose simultaneously
$$
                       A y+T B x\equiv b\pmod {S-2}.           \tag{6}
$$
Allow additional linear equations with ordinary short integer coefficients on $x$ alone or on $y$ alone. Minimize $2x^t F y$ plus arbitrary linear terms and a constant. Targets, lower terms and endpoints may have the usual long-word access. Threshold and bit access to a minimizer take polynomial space. The entries and ranks of all three matrices are unrestricted within these size conventions.

**Proof.** Reduce $b$ and use $T\equiv U\pmod{S-2}$ in every row. This gives
$$
                    A y+U Bx+(S-2)c=b\bmod(S-2)
$$
for signed integer $c$ of size $U^{\rm poly}$ since $S-2\ge S/2$. Apply Theorem 1 to the long digits $(x,y)$ and small variables $c$ with radices $(U,S)$. The matrix on the long digits has the form $[U B_0\ A_0]$ with constant short blocks, multiplying an extra equation confined to $x$ by $U$ if needed. The quadratic part on the long digits has only the two opposite cross blocks and a single layer.

On any $J$ write $P=\operatorname{diag}(U I_{x,J},I_{y,J})$. A row basis on $J$ has form $B'=B_* P$ with $B_*$ constant. For the quadratic part $H$ on $J$ we have $H=U^{-1}P H P$. In the notation of [the symmetric determinant calculation](windows.md#4-why-one-cycle-suffices),
$$
 \det\begin{pmatrix} H & (B')^t\\ B'&0\end{pmatrix}
       =(\det P)^2 U^{m-|J|}
            \det\begin{pmatrix} H & B_*^t\\ B_*&0\end{pmatrix},
             \qquad m=\operatorname{rank}B_*.
$$
Factor $P$ on both variable sides, then note each determinant term uses $|J|-m$ entries of the quadratic block. Every nonzero row pivot is likewise an integer times a monomial. Thus every nonzero determinant used in Theorem 1, with spanning lists from (2) of the window theorem, is an integer times a monomial in $U$. Its primitive polynomial has only zero roots. The short-remainder condition follows, proving the claim. $\square$

For $n$ growing, the first remainder $U$ cannot be replaced by a short polynomial in $S$ modulo $S-2$, by evaluation at two. In particular the corollary uses a genuinely long coefficient after the first division. It also handles (6) written as exact equations with unrestricted quotient variables and no cost on the quotients. These quotients have immediate finite bounds from the box and the data.

**Boundary of the method.** Even a shared multiplier does not keep the scaling in this proof if a variable occurs on both sides. For example a row $(U-3)x$ after reduction can give the next pivot $U-3$, leaving $3^K\bmod(U-3)$ when eliminating $S$. The calculation above supplies no short presentation for that remainder. In the full reduction [different roots already occur simultaneously](../../cubic-drift/shift.tex#L60-L131). Neither the two eliminations nor the constrained graph theorem decide unrestricted cubic unboundedness.
