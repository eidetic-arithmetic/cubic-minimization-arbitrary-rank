# A homogeneous cubic at one with a quadratic guard of rank four

**Jason Gray and Nick Etz · Eidetic Arithmetic**

27 December 2026 · Research draft developed with OpenAI Codex assistance in the proof, exposition and [arithmetic checks](check_scale_break.py).

## The two ranks

The [two-coordinate theorem](#two-active-coordinates-and-rank-four) gives **rank four with fixed guard** and **rank five with fixed cubic**. The first proof gives ranks six and seven. [A second rotation](#a-second-square-from-the-same-coordinate) saves one rank before the determinant construction saves the other.

**Theorem.** Let $A\subseteq\mathbb N$ be computably enumerable. There is a computable family of homogeneous integral forms $F_n,Q_n$ of degrees three and two, in a fixed number of variables, such that
$$
 n\in A\quad\Longleftrightarrow\quad
      \exists z\in\mathbb Z^N\qquad F_n(z)=1,\quad Q_n(z)=0.
$$
Replacing $Q_n=0$ by $Q_n\ge0$ gives exactly the same integral points. Suppressing the indices, either of the following choices is possible.

* $Q$ is fixed of rank **six**, signature $(1,5)$. The only input dependence of $F$ is the term $K y(a_1-ny)^2$ for a fixed positive integer $K$.
* $F$ is fixed. The quadrics have rank **seven**, signature $(1,6)$, and lie in one integral unipotent orbit.

In both cases the positive instances have infinitely many integral solutions. On those instances every solution has $y=1$. The uniform decision is c.e.-complete for a complete choice of $A$.

The [two-coordinate construction](two-guard.md#reading-a-tuple-from-two-integers) reads an arbitrary calculation from signed digits, provided each digit is small. Its negative real values allow [false solutions after homogenization](scale-obstruction.md#why-the-two-square-objective-cannot-be-homogenized-this-way). Here each bounded quantity is a *known residue* plus a multiple of its modulus. In the squared length divided by the modulus squared, only the square of that multiple is quadratic in the unknowns. We compute the rest by a single linear equation with polynomial coefficients. This gives a real lower bound strictly above zero and retains an exact integer test at one.

We first give the division and the bound. The subsequent arithmetic shows how **one of three squares can also carry every digit**. It uses [Sardari, Theorem 1.2](https://arxiv.org/pdf/1510.00462#page=2) in four variables. An [elementary variant](#one-more-coordinate-without-approximation) costs one more rank.

## Dividing a squared length

At scale one take four active integers $Y=(X,b,r,s)$. Use
$$
 L=4X^2+1,\qquad m\ge2,\qquad k=2m-1,\qquad
 q=L^k,\qquad H=q^9,\qquad C=16.
$$
The actual $m$ will be fixed by a polynomial for $A$. Put $e_i=2i-1$ for $1\le i\le m$. With additional integer slots $u_i$ define
$$
 B_i=L^{k-e_i}b,\qquad V_i=B_i+qu_i.
$$
The desired equality is
$$
 C^2 q^{16}\sum_i V_i^2+b^2+r^2+s^2=H^2.                     \tag{1}
$$
Introduce one integer $c$ with the report
$$
 2H^2 c=C^2\sum_i\left(L^{18k-2e_i} b^2+
                  2L^{18k-e_i} b u_i\right)+b^2+r^2+s^2-H^2.       \tag{2}
$$
This is affine linear in $(c,u)$ at fixed $Y$. Define the cost
$$
 J=1+c+\frac{C^2}{2}\sum_i u_i^2 .
$$
At (2), even over the reals,
$$
 J=\frac12+\frac{C^2q^{16}\sum_i V_i^2+b^2+r^2+s^2}{2H^2}.          \tag{3}
$$
Consequently $J=1$ forces (1). Conversely, **at every integral solution of (1)** the choice $c=-(C^2/2)\sum u_i^2$ is integral and meets (2). No divisibility assumption on the individual summands was used.

## Reading arbitrary signed computations

Choose a fixed integral polynomial $P$ in $d\ge1$ variables with
$$
 n\in A\quad\Longleftrightarrow\quad
       \exists a\in\mathbb Z^d\qquad a_1=n,\quad P(a)=0,
$$
by the Davis–Putnam–Robinson–Matiyasevich theorem and four squares. Take $D\ge1$ at least its degree. Use a slot $w_\alpha$ for each nonconstant monomial of degree at most $D$, write $w_0=1$ and put $a_i=w_{\mathbf e_i}$. Here $\mathbf e_i$ is a unit multi-index. List the digits $d_1,\ldots,d_m$ in this order:

1. the literal $1$,
2. $a_1,\ldots,a_d$,
3. all the remaining nonconstant monomial slots once each,
4. the literal $0$.

Thus $m\ge d+2$. For $1\le i\le m$ put $p_i=\sum_{j\le i} L^{2(j-1)}d_j$ and impose the linear reports
$$
                     b+L^{e_i}u_i=p_i.                              \tag{4}
$$
They give $V_i=L^{k-e_i}p_i$. By (1),
$$
 |p_i|\le L^{e_i}/C,\qquad
 |d_i|\le (L+1/L)/C<L/4\quad(i\ge2).                               \tag{5}
$$
Indeed subtract consecutive prefixes and divide by $L^{e_i-1}$. The first prefix requires $L\ge C$. In particular $X=0$ is excluded.

For a polynomial in formal variables $T_j$, write $[\cdot]$ for linear substitution of the slots $w_\alpha$ after expansion. Include $[P]=0$ and the moving report $a_1-n=0$. For each $\alpha\ne0$ let $i$ be its last nonzero index, $h=\alpha_i$, and add an integer quotient $z_\alpha$ and the report
$$
 L^{2ih}(w_\alpha+L^2 z_\alpha)=
 \left[\left(\prod_{j<i}T_j^{\alpha_j}\right)
          \left(b-1-\sum_{j<i} L^{2j}T_j\right)^h\right].             \tag{6}
$$
These too are affine linear in the passive slots with polynomial coefficients in $Y$. The expression on the right uses only earlier digits as formal variables.

To see exactness, (4) at $m$ gives $b\equiv p_m\pmod q$. Since $k\ge2d+2$, after removing $1$ and the earlier digits and dividing by $L^{2i}$ we obtain $a_i$ modulo $L^2$. Induct on the last nonzero index to evaluate the right of (6) at the true earlier monomials. Cancelling $L^{2ih}$ gives $w_\alpha\equiv a^\alpha\pmod{L^2}$. Within this index induct on total degree. For degrees above one,
$$
  |w_\alpha-a_i w_{\alpha-\mathbf e_i}|<L/4+L^2/16<L^2 .
$$
The congruence forces equality, and the linear moments are the digits themselves. This proves $P(a)=0$.

Conversely fix any such tuple $a$, set $w_\alpha=a^\alpha$ and let $X$ tend to positive infinity. **Every** $b\equiv p_m\pmod q$ makes (4) and (6) soluble in the quotient slots. Indeed $p_m-p_i$ is divisible by $L^{2i}$, and the same cancellation in (6) now proves the required divisibility. The $V_i$ are independent of the chosen lift of $b$, and $V_i/q=p_i/L^{e_i}=O_a(1/L)$. Thus
$$
 N_0=q^2-C^2\sum_i V_i^2>0,\qquad
 N_0\equiv1\pmod8,\qquad N_0\equiv-C^2\pmod L                     \tag{7}
$$
for all sufficiently large $X$. The last congruence uses $V_m=p_m\equiv1\pmod L$ and $L\mid V_i$ for $i<m$.

## Prescribing one of the three squares

**Lemma.** For all sufficiently large positive odd $q$ admitting a square root of $-1$ modulo $q$, every $N_0>0$ prime to $q$ with $N_0\equiv1\pmod8$, and every residue $b_0$ modulo $q$, there exist integers $b,r,s$ with
$$
             b^2+r^2+s^2=q^{16}N_0,\qquad b\equiv b_0\pmod q.        \tag{8}
$$
The threshold is independent of $N_0$ and $b_0$.

By Legendre's three-square theorem choose a pure integral Hamilton quaternion $U$ of norm $N_0$. We will take $b,r,s$ to be the three components of $A U\bar A$ for a quaternion $A$ of norm $q^8$. Its real part is zero and the norm is $q^{16}N_0$.

For $p^a\parallel q$ work in $R=\mathbb Z/p^a\mathbb Z$ and let $\iota^2=-1$ there. The matrices
$$
 \mathbf i=\begin{pmatrix}\iota&0\\0&-\iota\end{pmatrix},
 \qquad \mathbf j=\begin{pmatrix}0&1\\-1&0\end{pmatrix}
$$
identify the quaternion algebra over $R$ with $M_2(R)$, with norm the determinant and conjugation the adjugate. Indeed $1,\mathbf i,\mathbf j,\mathbf i\mathbf j$ form a basis since $2\iota$ is a unit. Modulo $p$, $U$ is traceless with nonzero determinant, hence nonscalar. Choose $S\in\mathrm{SL}_2(R)$ so that $S U S^{-1}$ has upper right entry $e$ a unit. For instance take as second column of $S^{-1}$ a lift of a vector which is not an eigenvector, and complete it to determinant one.

With $T=\left(\begin{smallmatrix}1&0\\z&0\end{smallmatrix}\right)$ set $A_*=TS$. Then $A_*$ is primitive at $p$, has determinant zero in $R$, and
$$
 A_* U\bar A_*=
        \begin{pmatrix}-ez&e\\-ez^2&ez\end{pmatrix}.
$$
Choose $z=-\iota b_0/e$, giving the required $\mathbf i$ component. The Chinese remainder theorem prescribes a single four-vector modulo $q$.

Apply [Sardari's Theorem 1.2](https://arxiv.org/pdf/1510.00462#page=2) to the ordinary sum of four squares, modulus $q$, odd target $q^8$ and a fixed small real ball on the unit sphere. At primes dividing $q$ the stipulated class lifts to norm $q^8$ by Hensel's lemma since one coordinate is a unit and $p$ is odd. At every other prime the integral vector $(q^4,0,0,0)$ works locally. Writing $\rho$ for the fixed radius, $q^8/(\rho^{-1}q)^{6+1}=\rho^7 q$ tends to infinity. The implicit threshold in that theorem depends only on the fixed compact set and the exponent for this form, so this works uniformly in the class. The theorem gives $A$ in the prescribed class. This proves the lemma.

In (7) the odd $L$ has square root $2X$ of $-1$ modulo $L$, which lifts to $q=L^k$ since the derivative is a unit. Also $N_0$ is prime to $q$. Apply (8) with $b_0=p_m$ to obtain precisely (1). This completes the arithmetic construction.

## A uniform bound before the reports are exact

We give the full cubic to address a possible failure of the division in (2). A small error in computing a power can grow with the active variables. In particular no restriction on the size of $b,r,s$ is available in advance.

Use the [rectangular table](rectangular.md#a-rectangular-table) on $Y=(X,b,r,s)$. Denote the entire vector of slots by $w$, including the literal $1$, the passive slots above, and **the active coordinates $b,r,s$ themselves**. These three slots are identified with the original variables. Take an independent integer entry $Z_{j,v}$ for every row $Y_j$ and slot $v$. Introduce any needed further multiplication slots. At exact evaluation $Z_{j,v}=Y_j v$. Any polynomial in $Y$ times a starting slot can be evaluated by successive reports $v'-Z_{j,v}=0$. Use these to read (4), (6), $[P]=0$ and, in rank six, $a_1-n=0$.

For (2) use the following specific order. Obtain $b^2,r^2,s^2,b u_i$ by a **single** table entry each, with no copy of the second factor. Store an entry needed by a later step in a slot by a linear equality. Starting at one of these slots, at $c$, or at the literal $1$, a step $v\mapsto Lv$ uses two reports
$$
            h-Z_{X,v},\qquad v'-v-4 Z_{X,h}.                        \tag{9}
$$
Repeat for the required exponents and combine the terminal slots by the coefficients of (2) to make its final linear report. Let $\mathcal L$ denote all the reports used. Include the constant slot only once in the slot vector.

At scale one put
$$
\begin{aligned}
 R&=t\|w\|^2-2Y^t Z w+\|Z\|_F^2+\|\mathcal L\|^2\\
  &=(t-\|Y\|^2)\|w\|^2+\|Z-Yw^t\|_F^2+\|\mathcal L\|^2 .
\end{aligned}
$$
For real $t\ge\|Y\|^2$ set $E=\sqrt R$. Every table error and every report has magnitude at most $E$. The initial products differ from their exact values by at most $2E$ after storage. At each step (9),
$$
                  |v'-Lv|\le(5+8|X|)E\le9 L E .
$$
Hence each terminal slot after $j\le18k$ steps differs from $L^j$ times its true starting value by at most $(2+9j)L^j E$. The use of literal active coordinates above ensures that **no error is subsequently multiplied by $b,r,s$ or any $u_i$**. With, for example,
$$
                 B=1+(3m C^2+6)(2+162k),
$$
the residual in the actual polynomial equation (2) is at most $B H^2 E$. This follows by summing the absolute terminal coefficients and adding the final report error. Therefore (3) with the same $V_i=B_i+qu_i$ is accurate to within $B E$, regardless of any errors in (4) or (6). Choose $K=2(B+1)^2$. Then
$$
 J+K R\ \ge\ \tfrac12-BE+K E^2\ \ge\ \tfrac38 .                   \tag{10}
$$
Moreover for $R\ge1$ this exceeds one. This is the positive lower bound needed to control every scale.

## The homogeneous pair

Replace the literal $1$ by $y$ and homogenize all affine reports linearly with $y$. In rank seven omit $a_1-ny$ from the reports and put $D_n=(a_1-ny)^2$. In rank six put $D_n=0$. Use
$$
\begin{aligned}
 Q &=yt-\|Y\|^2-D_n,\\
 F &=y^3+y^2c+\frac{C^2}{2}y\sum_i u_i^2
     +K\left(t\|w\|^2-2Y^t Z w+y(\|Z\|_F^2+\|\mathcal L\|^2)\right).
\end{aligned}                                                       \tag{11}
$$
The rank-seven shear replaces $a_1$ by $a_1-ny$ in the guard at zero, fixing all other coordinates.

Suppose $F=1$ and $Q\ge0$. At $y=0$ the cubic is even. Otherwise divide every coordinate by $y$. The resulting real point at scale one has $t\ge\|Y\|^2$ and $J+K R=1/y^3$. By (10) the integer $y$ must be one. Now $R$ is a nonnegative integer, so $R=0$. The constant slot implies $t=\|Y\|^2$, forcing $D_n=Q=0$. Every table entry and report is exact. Thus (1) holds, the digit calculation proves $P(a)=0$, and both versions give $a_1=n$.

Conversely the lifts supplied by (7)–(8) have $c$ as specified after (3). Evaluate the table and every multiplication slot exactly with $y=1,t=\|Y\|^2$. Then $F=1,Q=0$. The values of $X$ are unbounded. This proves the theorem.

## One more coordinate without approximation

For an elementary variant take $Y=(X,b,r,s,v)$, replace $H$ by $q$ and use $r^2+s^2+v^2$ in place of the three correcting squares $b^2+r^2+s^2$. In (1)–(3) replace $q^{16}$ by $1$ and $18k$ by $2k$ in the two exponents of (2). Identify $v$ with its own slot as for $r,s$ and read its square by a single table entry. The report estimate still holds with the displayed $B$. Take $b=p_m$ outright and use Legendre's theorem on (7) for the three independent squares. This gives rank seven for fixed guard and eight for fixed cubic with no use of Sardari.

The lower bound (10) explains the distinction from a signed budget on the same cone. Accurate calculations spend exactly one at scale one. Even inaccurate calculations on the real cone spend at least $3/8$. The construction does not decide solubility of a single signed cubic without a guard.

## A second square from the same coordinate

**Theorem.** All conclusions of the [first theorem](#the-two-ranks) hold with rank **five**, signature $(1,4)$, for fixed guard, or rank **six**, signature $(1,5)$, for fixed cubic.

We will make $s$ a known residue too. In (8), forcing $r$ to be divisible by the square root of a modulus gives a factorization of $s^2+b^2$ modulo the **whole** modulus. A fixed rotation arranges both this divisibility and the choice of factor. The remaining rotation still permits a prescribed $b$ modulo $q$.

Retain the digits, $k$ and $C$. Redefine
$$
 D_*=4^{18k},\qquad x=2D_*X,\qquad L=1+x^2,\qquad q=L^k,
 \qquad H=q^{18}.
$$
The following integral polynomial in $X$ has even coefficients and degree at most $36k-1$. Use
$$
        \eta=x\sum_{j=0}^{18k-1}\binom{2j}{j}(L/4)^j.
$$
The factor $2D_*$ clears the denominators with a factor of two left over. Squaring the truncated series for $(1-L)^{-1/2}$ gives
$$
             \eta^2\equiv-1\pmod H,\qquad \eta\equiv x\pmod L.      \tag{12}
$$
These congruences are evaluated at integers $X$ with odd $L$, so the powers of four in the series are units. The polynomial degree bound will control errors over the reals.

### Fixing the factor of the norm

For all sufficiently large $X$ take the same $N_0$ and $b_0=p_m$ as in (7), computed at this $L$. We claim that
$$
 b^2+r^2+s^2=q^{34} N_0,\qquad
 b\equiv b_0\pmod q,\qquad s\equiv \eta b\pmod{2H}                 \tag{13}
$$
has an integral solution.

Choose $U$ as before with norm $N_0$, arranging that its $\mathbf j$ component is odd. Exactly one coordinate is odd by (7). Take the fixed quaternion
$$
 W=(x+\mathbf j)^{9k}=d+f\mathbf j,\qquad d^2+f^2=q^9 .
$$
Modulo each prime of $L$, $f$ is a unit and $d\equiv xf$. Indeed the pair starts at $(x,1)$ and the update $(d,f)\mapsto(xd-f,d+xf)$ multiplies the second entry by the unit $2x$ in this residue class. In particular $d/f$ and $\eta$ are roots of $-1$ modulo $q^9$ agreeing modulo every prime of $q$, so they agree modulo $q^9$ by uniqueness of simple lifting.

Take $A$ of norm $q^8$ as specified below, and write $A U\bar A=(a,h,c')$ in pure coordinates. The components of $W A U\bar A\bar W$ are
$$
 b=(d^2-f^2)a+2dfc',\qquad
 r=q^9 h,\qquad s=(d^2-f^2)c'-2dfa .                                \tag{14}
$$
They have the norm in (13), and $s\equiv\eta b\pmod{q^9}$ by $d\equiv\eta f$. Once $b\equiv b_0\pmod q$ is arranged, $b$ is a unit modulo $q$ since $b_0\equiv1\pmod L$. Now $H\mid b^2+s^2$ by (14) and the norm. Thus $H\mid(s-\eta b)(s+\eta b)$, and the second factor is a unit at every prime of $H$. Also $s$ is even. Conjugation by any quaternion of odd norm fixes every component modulo two because the algebra is commutative modulo two. Together with (12) this proves the last congruence in (13).

To arrange $b$ apply the same [four-square approximation](#prescribing-one-of-the-three-squares) to $A$, at norm $q^8$ and modulus $q$. Here are the new local classes. Work in the matrix model there with $\iota=\eta\bmod p^a$ at $p^a\parallel q$. By (7), $-N_0$ has a square root $\lambda$ in this ring lifting $C$ modulo $p$. The matrix $U$ is conjugate by a determinant-one matrix to $\operatorname{diag}(\lambda,-\lambda)$. Indeed the two eigenprojections given by $(1\pm U/\lambda)/2$ split the module into rank-one summands, and one eigenvector can be rescaled to normalize the determinant. A further upper triangular unipotent conjugation prescribes the upper right entry $e$ arbitrarily since $2\lambda$ is a unit. Call the combined matrix $S$. Take
$$
       A_*=\begin{pmatrix}1&0\\0&0\end{pmatrix}S,\qquad
       A_* U\bar A_*=\begin{pmatrix}0&e\\0&0\end{pmatrix}.
$$
This is a primitive class for $A$ of norm zero modulo $p^a$. It gives $a=0$, $c'=e/(2\iota)$ in (14), hence $b=f^2 e$ in that ring. Choose $e=b_0/f^2$. The local lifts and size hypothesis are exactly those already checked. This proves (13).

### The three active coordinates

Keep only $Y=(X,b,r)$ active. Use a new passive integer $v$ and write $s=\eta b+2Hv$. Equations (4)–(6) are unchanged. For (1) replace $q^{16}$ by $q^{34}$, and use the following replacements for (2) and $J$:
$$
\begin{aligned}
 2 H^2 c={}& C^2\sum_i\left(L^{36k-2e_i} b^2+
                     2L^{36k-e_i}b u_i\right) + (1+\eta^2)b^2
                         + r^2 + 4H\eta b v-H^2,\\
 J={}& 1+c+\frac{C^2}{2}\sum_i u_i^2+2v^2 .
\end{aligned}                                                       \tag{15}
$$
Expansion again gives (3) with the same replacement $q^{34}$ for $q^{16}$. Thus (13) supplies actual integral lifts with $J=1$ and $c=-(C^2/2)\sum u_i^2-2v^2$. Conversely (5) still follows from the resulting norm equation.

For the error estimate expand (15) as a linear combination of powers of $X$ times
$$
                  1,\quad c,\quad b^2,\quad r^2,\quad b u_i,\quad b v .
$$
Every exponent is at most $72k$, using the degree of $\eta$. Compute each product at the start by a single table entry as before. Then use successive multiplications by $X$, with a linear report storing each output. After $j$ steps the error is at most $(2+2j)\max(1,|X|^j) E$ by induction. For $j\le72k$ the maximum is bounded by $H^2=L^{36k}$. If $T$ is the sum of the absolute coefficients in the expanded report, use $B=1+(2+144k)T$ and $K=2(B+1)^2$ in (10). This establishes (10) for (15) without a bound on $b,r$ or any passive slot.

Finally add $2yv^2$ to the cubic (11), with the new table and $K$. The same scale argument forces $y=1$ and $R=0$. The fixed guard now has rank five. Moving the input report to the guard gives rank six, preserving the indicated shear. This proves the stronger theorem.

## Two active coordinates and rank four

**Theorem.** All conclusions of the [first theorem](#the-two-ranks) hold at rank **four**, signature $(1,3)$, for fixed guard, and rank **five**, signature $(1,4)$, for fixed cubic. In particular the [lower square](one-square-guard.md#the-two-versions) can be removed at both ranks while retaining the solubility test with either guard. We make no assertion about surjectivity on the other levels.

Here is a different division. Give each signed witness a separate sphere. Modulo its squared radius the four-square form is a determinant. One active integer can select a row relation on **every** determinant and at the same time test every product by the Chinese remainder theorem. A cubic correction for two multiplication errors will be important.

### The determinant and its errors

Take independent active variables $X,b$. For a fixed positive integer $g$ put $x=gX$ and $L=1+x^2$. With passive coordinates $A,B,u,v$ define
$$
 a=A-xu,\qquad c=B-xv,\qquad
 C=-B+2xv,\qquad D=A-2xu,\qquad N=a^2+u^2+c^2+v^2 .
$$
Thus $AD-BC=N-L(u^2+v^2)$. Introduce passive slots $z,w,z',w'$ and the four expressions
$$
\begin{aligned}
 e_z&=z'-xz,& e_w&=w'-xw,\\
 f_z&=C-bA-z-xz',& f_w&=D-bB-w-xw'.
\end{aligned}                                                       \tag{16}
$$
Vanishing amounts to $C=bA+Lz$, $D=bB+Lw$ with the specified intermediate products. Define a cubic at scale one by
$$
 J=u^2+v^2+Aw-Bz+u e_w-v e_z.                                        \tag{17}
$$
The last two terms use the *actual products* $xw,xz$. In particular these terms cost degree three even though the values in (16) will also be checked by the table. Directly,
$$
 \frac NL-J
 =\frac{A f_w-B f_z+(xA-Lu)e_w-(xB-Lv)e_z}{L}.
$$
Now $A^2+(xA-Lu)^2=L(a^2+u^2)$ and the corresponding identity holds for $B,v,c$. Therefore
$$
             |N/L-J|\le\sqrt{N/L}\,\|(f_w,f_z,e_w,e_z)\| .             \tag{18}
$$
Without the correction in (17) the coefficients of the intermediate errors would be $xA,-xB$ before division by $L$, too large for this estimate.

### The finite system

Use the same fixed signed polynomial representation of the c.e. set, compiled into integer slots $h_1,\ldots,h_m$ with $h_1=n$, fixed affine linear equations, and a list of product gates $h_i h_j=h_l$. Take $m\ge1$. Fix a prime $P\equiv1\pmod4$ with $P>2m$. Give each slot the block (16)–(17) with $g_i=4Pi$ and the additional relation
$$
                 a_i=4P p_i T_i(2h_i+1),                                 \tag{19}
$$
where the primes $p_i$ and fixed positive odd integers $T_i$ will be chosen below. In each block substitute
$$
 u_i=1+P\widehat u_i,\qquad
 A_i,B_i,v_i,z'_i,w'_i\ \in\ P\mathbb Z                             \tag{20}
$$
by writing each listed multiple as $P$ times a fresh slot. Leave $z_i,w_i$ unrestricted. Then $J_i-1$ is **coefficientwise** divisible by $P$, since $P\mid g_i$.

For the moment require (16) to vanish and test
$$
                            \sum_i J_i=m.                               \tag{21}
$$
By (18) this bounds every $N_i/L_i$ by $m$. Equation (19) excludes $X=0$ and gives $|h_i|\le V(1+|X|)$ with, for example, $V=1+m(1+\max_i g_i)$. For each product gate use a different positive integer $d_j>4V^2+2V$, put $M_j=1+d_j X^4$, and require
$$
              b\equiv h_i\pmod {M_j},\qquad b h_{i'}\equiv h_l\pmod {M_j}
                       \qquad(h_i h_{i'}=h_l).                         \tag{22}
$$
At $|X|\ge1$ the bound gives $|h_i h_{i'}-h_l|< M_j$, so the gate is exact. These congruences are linear in passive slots with polynomial coefficients in $X,b$, using an additional integer quotient for each. Thus the required system implies membership.

### A sieve with constants independent of the progression

We include the short sieve argument used to choose $X$. For any fixed degree bound $d$ there is an effective integer $R_d$ with the following property. Let $G$ be an integral polynomial of degree at most $d$, nonzero modulo each prime, and with no fixed prime divisor. For arbitrarily large positive $t$, every prime factor of $G(t)$ exceeds any specified fixed threshold and there are at most $R_d$ prime factors counted with multiplicity. We only need nonconstant $G$. First prescribe classes avoiding the finitely many primes up to the larger of the threshold and $2d$, and work on this progression. Outside those primes there are at most $d$ forbidden classes modulo each prime. All constants in the bound $R_d$ will be independent of the coefficients and progression.

Count parameters in $[Y,2Y]$ in this progression, using its new integer parameter. Put $Z=Y^\alpha$ and group the remaining primes below $Z$ in intervals $(Z^{2^{-j-1}},Z^{2^{-j}}]$, $j\ge0$, omitting empty groups. For comparison assign independent uniform residues at the primes. In each group the sum of failure probabilities is at most $4d$. Indeed $\sum_{p\le s}(\log p)/p\le2\log s$ by bounding $\sum_{p\le s}\lfloor s/p\rfloor\log p$ by $\log(\lfloor s\rfloor!)$. The probability of no failure in a group is at least $\exp(-8d)$ since each failure probability is at most $1/2$.

If $n_j$ failures occur in a group, put
$$
 U_j=\sum_{a=0}^{2(h+j)}(-1)^a\binom{n_j}{a},\qquad
 E_j=\binom{n_j}{2(h+j)+1}.
$$
By Bonferroni, $U_j-E_j\le\mathbf1_{n_j=0}\le U_j$. Telescoping the product shows that
$$
             \prod U_j-\sum_j E_j\prod_{i\ne j} U_i
$$
is a lower bound for survival. Its independent expectation is at least half the product of the mean $U_j$ if $h$ is large enough in terms of $d$. Indeed the sum over $j\ge0$ of $e^{8d}(4d)^{2(h+j)+1}/(2(h+j)+1)!$ can be made smaller than $1/2$. There are $O(1+\log\log Z)$ groups, giving an expectation at least a negative power of $\log Y$.

On expansion, each squarefree divisor occurs at most once, with absolute coefficient one. Each divisor is at most $Z^{4h+6}$ by summing $(2(h+j)+1)2^{-j}$. For each, counting residue classes by the Chinese remainder theorem incurs error at most twice the divisor. Taking $\alpha=1/(4(4h+6))$, the total counting error is $O(Y^{1/2})$, smaller than the main term. Thus some parameter survives. Its polynomial value has size $O_G(Y^d)$ with the progression fixed and all its prime factors at least $Y^\alpha$. We may take $R_d=\lceil(d+1)/\alpha\rceil$.

### A finite list of rotations

We construct the constants $T_i$ and prove that every fixed tuple $(h_i)$ has the required block lifts for arbitrarily large $X$. The polynomials $L_i=1+g_i^2 X^2$ and $M_j=1+d_j X^4$ are pairwise coprime over $\mathbb Q$, by their distinct coefficients and the sign of the mixed substitution $1+d_j/g_i^4$. Include the primes dividing their pairwise resultants, all primes dividing $2P\prod_i g_i$ and the primes through $4m$ in a finite exceptional list. Select distinct primes $p_i\equiv1\pmod4$ outside the list. Take
$$
                 T_i=p_i^{2e_i},\qquad R_*=R_{2m}
$$
with $e_i$ sufficiently large as follows.

For each $i$, consider pure quaternions $U$ modulo $p_i P$ with norm one modulo $p_i$ and norm $T_i^{-2}$ modulo $P$. For **each** such class we need $2R_*+1$ integral quaternions $Z$ of norm $T_i$ for which
$$
 (ZU\bar Z)_1\ne0\pmod{p_i},\qquad
 ZU\bar Z\equiv (1,0,0)\pmod P                                     \tag{23}
$$
in pure coordinates. Let $R_Z$ denote the real three-by-three matrix of $U\mapsto ZU\bar Z$. Require also that for any three different choices in the list the three complex rows
$$
                             (0,1,\mathrm i)R_Z                         \tag{24}
$$
are independent, with $\mathrm i^2=-1$.

To see existence, at $p_i$ use the [primitive norm-zero class](#prescribing-one-of-the-three-squares) with prescribed first component one. At $P$ the matrix model there applies since $P\equiv1\pmod4$. Prescribe a conjugation from $U$ to $\mathbf i/T_i$ where $\mathbf i$ denotes the first quaternion unit. The two matrices have the same trace and determinant and distinct eigenvalues $\pm\sqrt{-1}/T_i$. An eigenbasis rescaling allows the conjugating matrix to have determinant $T_i$, giving (23) since the adjugate is $T_i$ times the inverse. Both norm classes lift by a unit derivative. The integral vector $(p_i^{e_i},0,0,0)$ suffices at every other prime.

On the real unit sphere choose $2R_*+1$ fixed small balls whose rotations satisfy (24) for every choice of one point in each. For instance rotate through distinct angles about the second axis. The rows then have first and third entries $\mathrm i$ times points on a unit circle, with middle entry one. No three distinct points of the circle are collinear. Independence persists in small balls. Apply [Sardari, Theorem 1.2](https://arxiv.org/pdf/1510.00462#page=2) at odd norm $T_i$ and fixed modulus $p_i P$, once per ball. This works for all sufficiently large $e_i$, uniformly over the finite list of residue requirements. The constants are computable by increasing $e_i$ and testing (23)–(24) on the finite norm shells. No effective threshold in the approximation theorem is needed.

Enlarge the exceptional list by the prime divisors of the nonzero Gaussian integer norms of the determinants in (24) for all the chosen lists. In the following prescriptions exclude all the selected $p_i$ from this enlarged list. They will be handled separately.

### Simultaneous integral lifts

Fix any signed tuple $(h_i)$. Require $X$ to be zero modulo each prime of the enlarged exceptional list and each prime dividing $\prod_i(2h_i+1)$, still excluding the selected $p_i$. At each $p_i$ prescribe
$$
 L_i\equiv T_i^2\pmod{p_i T_i^2}.            \tag{25}
$$
A root of $L_i$ modulo $p_i$ is simple, so this is possible. These conditions specify a progression. On it each
$$
                     G_i=L_i/T_i^2
$$
is an integral polynomial in the new parameter. The product $G=\prod_i G_i$ is a unit at all the selected primes since $G_i\equiv1\pmod{p_i}$ and no other $L_j$ vanishes there. At the other prescribed primes it is also a unit. Outside those primes it is a nonzero polynomial in reduction with degree at most $2m<p$. The sieve therefore gives arbitrarily large $X$ for which the union of all prime factors of the $L_i$ outside the selected primes has cardinality at most $R_*$. The entire list of moduli $L_i,M_j$ is pairwise coprime by the resultant exclusions.

For each $i$ the integer
$$
               n_i=G_i-(4P p_i(2h_i+1))^2
$$
is positive for large $X$, is one modulo eight, and satisfies the norm prescriptions preceding (23). Take a pure integral quaternion $U$ of norm $n_i$ by Legendre's theorem. For $Z$ in the corresponding list write $(u_i,c_i,v_i)=ZU\bar Z$. With $a_i$ from (19), this gives $N_i=L_i$. Define $A_i=a_i+x_i u_i$, $B_i=c_i+x_i v_i$. We claim there is a choice for which $A_i,B_i$ generate the unit ideal modulo $L_i$.

Indeed at $p_i$ the coordinate $a_i$ is zero and $x_i,u_i$ are units by (23), giving a unit $A_i$. No other selected prime divides $L_i$. At any remaining $p\mid L_i$, $a_i$ is a unit by the progression, so $n_i$ is a unit and $U$ is nonzero modulo $p$. At most two choices have $B_i=0\pmod p$. Otherwise three rows in (24) after the specialization $\mathrm i\mapsto x_i$ annihilate this $U$, impossible since their determinant remains a unit by the enlarged exceptional list. Thus at most $2R_*$ choices are lost. Take a survivor.

The identity $A_iD_i-B_iC_i=N_i-L_i(u_i^2+v_i^2)$ gives a zero determinant modulo $L_i$. Primitivity of the first row gives a residue of $b$ modulo $L_i$ taking that row to the second by scalar multiplication. This follows directly by solving at a unit coordinate on each prime power. If the tuple meets the desired gates, choose also the residue $b=h_i$ modulo the modulus of each gate (22) with first slot $h_i$. All prescriptions coexist by the Chinese remainder theorem. They give integral $z_i,w_i$ in (16), and we set $z_i'=x_i z_i,w_i'=x_i w_i$. By (23) and $P\mid x_i,a_i$, all restrictions (20) hold. Every $J_i=1$, giving (21). This proves the lift.

### The rank-four cubic

Form the rectangular table with the two active coordinates $(X,b)$, constant slot one, and all required passive slots. Include reports for the fixed affine equations, (19), (22), and (16), using the moving input report $h_1-n$ in rank four. In (16) each product with $X,b$ uses its table entry directly. A linear combination of starting slots, as in (20), uses the same combination of entries, or one can include those linear combinations literally as additional slots in the table vector. Use the latter convention here. Compute $R$ as in the [uniform bound](#a-uniform-bound-before-the-reports-are-exact) including these reports. With $E=\sqrt R$, each true $e$ in (16) has magnitude at most $(1+g_i)E$ and each $f$ at most $(2+3g_i)E$. Let $B_*=2(2+3\max g_i)$, $K=2+m B_*^2$ and take the scale-one cubic
$$
           F^{(1)}=1+\frac1P\sum_i(J_i-1)+K R.                       \tag{26}
$$
It has integral coefficients by (20). On $t\ge X^2+b^2$ we get from (18)
$$
 F^{(1)}\ge 1-\frac mP+
       \frac1P\sum_i\left(\frac{N_i}{L_i}-B_* E\sqrt{N_i/L_i}\right)
                         +K E^2
        \ge 1-\frac mP+2R>\frac12 .
$$
Thus the same lower bound holds before any product has been certified.

Homogenize (26) to degree three in $y$ and take $Q=yt-X^2-b^2$. In the fixed cubic version omit the moving input report and subtract $(h_1-ny)^2$ in $Q$. At $y=0$ the guard $Q\ge0$ forces $X=b=0$. All the cubic terms of (17) then vanish, and the table contributes an even integer. At any nonzero $y$, division by $y$ and the last bound force $y=1$ on $F=1,Q\ge0$, then $R=0$ by integrality. As before the constant slot gives $Q=0$ and both versions enforce $h_1=n$. The system (19)–(22) recovers the signed computation. Conversely the simultaneous lifts at unbounded $X$ give $F=1,Q=0$ at exact table entries and $t=X^2+b^2$. This proves the rank-four and rank-five assertions.
