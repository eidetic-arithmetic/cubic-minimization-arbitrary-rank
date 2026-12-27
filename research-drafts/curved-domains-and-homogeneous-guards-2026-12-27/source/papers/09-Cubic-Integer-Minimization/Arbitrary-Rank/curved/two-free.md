# An undecidable cubic on an ordinary paraboloid with just two free coordinates

**Jason Gray and Nick Etz · Eidetic Arithmetic**

27 December 2026 · Research draft with OpenAI Codex assistance in proof and exposition · [Arithmetic checks](check_two_free.py)

## The image with two free coordinates

**Theorem.** For every computably enumerable set $A\subseteq\mathbb N$ there are a fixed dimension, an integral cubic $F$ and two integral linear forms $L_1,L_0$ such that on the integer points of
$$
           H\ge\|z\|^2,\qquad U,V\ \text{free},                    \tag{1}
$$
the polynomial $F_n=F+(L_1-nL_0)^2$ has image
$$
                  \begin{cases}
                     \mathbb Z& n\in A,\\
                     \mathbb Z_{\ge0}& n\notin A .
                  \end{cases}
$$
Exactly the same assertions hold on $H=\|z\|^2$. On a negative input $F_n$ is coercive on the feasible lattice and has a unique minimizer. On a positive input a polynomial path of degree bounded independently of $n$ witnesses unboundedness below. On **every** input the objective tends to positive infinity along every nonconstant feasible straight ray. Its Hessian in the two free variables is a fixed positive scalar multiple of the identity.

In particular the span of the recession cone has dimension three. [One recession ray](one-ray.md#one-inequality) admits exact minimization, and the [one-free-coordinate theorem](one-free-hard.md#one-free-coordinate-suffices) now settles the remaining case of (1). For the different question of the rank of the squared part, [two squares](../../../10-Signed-Cubic-Equations/gram/two-guard.md#the-result) already suffice with many free coordinates, and [one square](small-certificates.md#complexity-with-unrestricted-dimension) admits polynomial certificates.

We use the [signed digit calculation](../../../10-Signed-Cubic-Equations/gram/two-guard.md#reading-a-tuple-from-two-integers) but replace its rectangular table. The cost of putting a vector and one row of products inside the ball is paid by two free coordinates. The remaining determinant error in the objective is useful. One of the rows is used **again**, as a new vector on which to test every multiplication at larger scale. The problem is how to stop the row of powers when the test applies to every entry. We return its last entry to the first and charge only a small integer remainder to the next row.

## Paying for a vector and one row

Take integer vectors $w,Z$ of equal length and a vector $L$ of affine linear forms, of denominator dividing three. The data will be functions of the ball coordinates $z$, one of which is $X$. Put $D_w=\|w\|^2$ and arrange that
$$
              25(1+\|z\|^2)=25X^2+D_w+\|Z\|^2.                     \tag{2}
$$
Use the cubic
$$
 \begin{split}
 E={}&25(1+H)D_w-50X w^t L+25\|L\|^2\\
     &\quad+U^2-2U D_w+V^2-2V w^t Z .
 \end{split}
$$
Completing squares gives the identity
$$
 \begin{split}
 E={}&25(H-\|z\|^2)D_w+25\|Xw-L\|^2\\
     &+(U-D_w)^2+(V-w^t Z)^2
                         +\sum_{i<j}(w_iZ_j-w_jZ_i)^2.               \tag{3}
 \end{split}
$$
Thus if $Z$ is proportional to $w$, the last sum costs nothing. Conversely a bound on $E$ and just one large coordinate of $w$ give a precise common multiplier.

Each ordinary index carries two slots $s,v$ and an additional integer $p$. It contributes two consecutive entries to each of the vectors,
$$
                w=(5s,4v),\qquad Z=(3v,5p).                         \tag{4}
$$
Call these the first and second positions at the index. A terminal index instead carries $s,p$ and contributes just $w=5s,\ Z=5p$. Use a single literal $s=1$ at a specified ordinary index. All other slots, including all $p$'s, are distinct coordinates of $z$ in addition to $X$. Equation (2) holds because $3^2+4^2=5^2$. In particular $v$ at an ordinary index is at once a product reading and a new input.

## The finite list of rows

By the Davis–Putnam–Robinson–Matiyasevich theorem and four squares fix an integral polynomial $P$ in $d\ge1$ variables with
$$
            n\in A\ \Longleftrightarrow\
            \exists a\in\mathbb Z^d,\quad a_1=n,\quad P(a)=0 .
$$
Fix a degree bound $D\ge1$ for $P$, and put $J=10(d+1)(D+2)$, $K=2J$. Use a symbol $B$ for each of
$$
        1,\qquad u_\alpha,\qquad q_\alpha\quad(1\le|\alpha|\le D).
$$
We identify $u_0=1$ and $a_i=u_{\mathbf e_i}$. For each $B$ and $0\le l\le D$ make a row of $K$ ordinary indices $(B,l,i)$ with $0\le i<K$. Append one terminal index $(B,D+1,0)$ for each $B$. At $(1,0,0)$ take the literal $s=1$ and call the corresponding $v$ coordinate $M$. Use $s_{B,0,0}$ for the value of $B$.

The intended readings with $R=M-X^K$ are
$$
                  s_{B,l,i}=X^iR^l B,\qquad v_{B,l,i}=M s_{B,l,i}. \tag{5}
$$
Only the first formula concerns terminal indices. Here are all the entries of $L$.

* For $i<K-1$ in an ordinary row take the two $w$ entries of the next index, namely $(5s_{i+1},4v_{i+1})$, suppressing $B,l$.
* For $i=K-1$ write $h=s_{B,l+1,0}$, let $Z_h$ be the $Z$ entry paired with $5h$, and write $v_0,p_0$ for the slots at the start of **this** row. Use
$$
                     (5v_0-5h,\quad 25p_0/3-4Z_h/3).              \tag{6}
$$
Indeed $X^K s_0=M s_0-h$. At $Z=(3M/5)w$ the second entry in (6) is $4M(v_0-h)$.
* On all terminal indices use $L=0$. Include eight further terminal indices with first slots $r_1,\ldots,r_8$, also with $L=0$.

Put
$$
 \begin{split}
 N_*={}& X^2+4s_{1,1,0}^2
          +\sum_{B,l:\ (B,l)\ne(1,0)} s_{B,l,0}^2
          +256\sum_{1\le|\alpha|\le D}s_{u_\alpha,0,J-1}^2\\
          &+\sum_{i=1}^4 r_i^2+2\sum_{i=5}^8 r_i^2 .                \tag{7}
 \end{split}
$$
The sum over $B,l$ includes $l=D+1$ and does not include the eight further indices.

## The remaining linear tests

In a polynomial in formal $T_j$, brackets mean expand and replace $T^\beta$ linearly by $u_\beta$. Use the equations
$$
 \begin{aligned}
 R&=\sum_{j=1}^d X^{2j}a_j,\qquad [P]=0,\qquad a_1=n,\\
 X^{2ik}(u_\alpha+X^2q_\alpha)
   &=\left[\prod_{j<i}T_j^{\alpha_j}
              \left(R-\sum_{j<i}X^{2j}T_j\right)^k\right]
             \qquad (1\le|\alpha|\le D).                             \tag{8}
 \end{aligned}
$$
In each last equation $i$ is the greatest index in the support of $\alpha$, $k=\alpha_i$. Each term after expansion is a constant times $X^i R^l B$ with $i<K,\ l\le D$, reusing $i$ for the power of $X$. Form the list $\mathcal L_n$ of linear residuals of (8) by substituting **$v_{B,l,i}$** for each such term without its constant. Thus one report is $v_{u_{\mathbf e_1},0,0}-nM$.

Take $C=300^2$ and define
$$
                     F_n=C(E+\|\mathcal L_n\|^2)+N_*-M .             \tag{9}
$$
Its coefficients are integral since $9\mid C$. All dependence on $n$ is the one linear square.

For later use, if (8) holds, $X\ne0$ and $|u_\alpha|<|X|/4$ for every nonconstant monomial slot, then $P(a)=0$. Indeed induct on last index. Once the earlier monomials have their true values the last equation gives
$$
             u_\alpha+X^2 q_\alpha
                    =\prod_{j<i}a_j^{\alpha_j}
                       \left(a_i+\sum_{j>i} X^{2(j-i)}a_j\right)^k . \tag{10}
$$
For this index proceed by total degree. The linear slots are the digits themselves. At higher degrees $u_\alpha-u_{\alpha-\mathbf e_i}a_i$ is divisible by $X^2$ and of magnitude less than $|X|/4+X^2/16<X^2$. This proves the assertion. Conversely any valid tuple with its true monomials gives integral $q_\alpha$ by (10). The lowest digit in (8) has an extra $X^2$ factor to ensure $25\mid M$ in the lifts below.

## Every sufficiently low value gives exact products

Take any feasible integer point with $M\ge1,\ F_n\le M$. Put $\epsilon=\sqrt M/100$, $\eta=\epsilon/(4M)$. By (3), (7) and (9) each minor, each entry of $Xw-L$ and each report has magnitude at most $\epsilon$, and $N_*\le2M$. In particular $|X|\le\sqrt{2M}$ and all row starts, including the literal one, have magnitude at most $\sqrt{2M}$.

The second position of the literal index has $w_*=4M$. Take $\lambda=Z_*/(4M)$ and $\mu=5\lambda/3$. The minors against this position give
$$
            |Z_j-\lambda w_j|\le\eta,\qquad
            |v_i-\mu s_i|\le\eta/3,\qquad
            |M-\mu|\le\eta/3.                                      \tag{11}
$$
The second estimate concerns every ordinary index, and the third follows at the literal. In particular $\mu\ge M/2$. For every row start, $|v_0-Ms_0|\le(1+\sqrt{2M})\eta/3<1$, so the product is exact.

Now consider **any** ordinary index. Write the first entry of $L$ as $5T$, with $T=s_{i+1}$ internally and $T=v_0-h$ at the last step. Its second entry is within $3\eta$ of $4\mu T$. Internally this follows from (11). In (6) use $25p_0/3=(5/3)Z_{\text{second at }0}$ and apply (11) to both $Z$ entries. The second-position residual therefore gives
$$
         4\mu |Xs_i-T|\le\epsilon+\tfrac43|X|\eta+3\eta< 2M .
$$
Since $Xs_i-T$ is integral it is zero. Thus all the power steps hold exactly. At the end $h=v_0-X^K s_0=R s_0$, including on the transition to the terminal. Moreover at every internal step
$$
          |Xv_i-v_{i+1}|\le(1+|X|)\eta/3<1
$$
by the exact power steps and (11). Starting from $v_0=M s_0$ proves (5) even in the largest slots. This argument controls a possible error in the common multiplier without assuming it is integral.

Every report now equals $M$ times the corresponding integer residual in (8). It has magnitude at most $\epsilon<M$, so all equations hold. By (7) we have $|M-X^{2J}|\le\sqrt{M/2}$, hence $|X|^J>\sqrt M/2$. In particular $X\ne0$, and
$$
                 |u_\alpha|\le\sqrt{2M}/(16|X|^{J-1})< |X|/4 .
$$
The digit argument proves $n\in A$.

## The two images and the recession directions

If $n\notin A$ the preceding result gives $F_n>M$ at $M>0$, and at $M\le0$ we have $F_n\ge-M$. Hence every sublevel bounds $M$, and then bounds $E$ and $N_*$. This bounds $X$, all starts and all terminal slots $s$. The first-position residuals bound the remaining $s$ successively. Minors against the literal position, with $w=5,\ Z=3M$, then bound every $v$ by using the first positions, and every $p$ by using the other positions. Now (3) bounds $H,U,V$. All sublevels are finite.

At $F_n=0$ necessarily $M=X=0$ on this input. The same argument with zero errors forces every slot except the literal to vanish, and $H=0,\ U=25,\ V=0$. These values do give zero. To obtain every nonnegative integer on any input keep $X=M=0$, vary just the first four $r$'s among the base coordinates and set $H=\|z\|^2,\ U=D_w,\ V=0$. The four-square theorem applies.

Suppose $n\in A$ and fix a valid tuple. Let $X$ grow through positive multiples of five, take $R,M$ from (8) and (5), and take the integral quotients of (10). Use the intended values everywhere with $Z=(3M/5)w$. Explicitly, at ordinary positions take $p=12Mv/25$ and at terminals take $p=3Ms/5$. All are integral since $25\mid M$. Take $H=\|z\|^2,\ U=D_w,\ V=w^t Z$. The reports and all terms in (3) vanish except the residuals on the terminal indices.

First set all $r_i=0$. Here $M\sim X^{2J}$, $R=O_a(X^{2d})$ and $q_\alpha=O_a(X^{2dD})$ by (10). Every $s_{B,l,0}$ has size $O_a(X^{2d(2D+1)})$ for $l\le D+1$. The squares of these numbers even multiplied by $X^2$ are $o(M)$ by the choice of $J$. Also $X^{2(J-1)}u_\alpha^2=o(M)$. Hence (9) is $-M+o(M)$ on a polynomial path. The quotients in (10) are polynomials since the constant term cancels and every other term contains $X^2$.

For a given $X$, varying the eight further terminals and updating $Z,H,U,V$ by the same formulas adds exactly
$$
           (625 C X^2+1)\sum_{i=1}^4 r_i^2+
           (625 C X^2+2)\sum_{i=5}^8 r_i^2 .
$$
The coefficients are consecutive. For any positive integer $a$, every integer at least $a(a-1)$ is a nonnegative combination of $a,a+1$, by division by $a$. Thus every increment above an $O(X^4)$ threshold is available by four squares twice. This is $o(M)$, so any prescribed signed integer is attained on the boundary for all sufficiently large $X$ along the path.

Finally a feasible straight ray must have constant $z$. If one of $U,V$ has nonzero slope its positive square dominates. Otherwise $H$ must increase and has strictly positive coefficient since $D_w\ge25$. This proves the theorem. $\square$

Without the moving report impose its vanishing as one homogeneous linear restriction instead. Every lift above already obeys it, and on that restriction the objectives agree. Thus even a **fixed** objective on (1) has the same dichotomy on these moving lattice sections.
