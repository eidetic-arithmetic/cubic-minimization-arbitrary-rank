# A single moving square on a paraboloid of rank two

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [The first use of bounded residues](eight-guard.md#six-signed-variables-and-a-positive-budget) · [The rectangular identity](rectangular.md#a-rectangular-table) · [Exact checks](check_two_guard.py)

## The result

**Theorem.** Fix any computably enumerable set $A\subseteq\mathbf N$. In a fixed dimension there are an integral cubic $F$ and integral linear forms $L_0,L_1$ such that
$$
                   F_n=F+(L_1-nL_0)^2
$$
has the following image on the integer points of the fixed convex region
$$
                   t\ge X^2+M^2                                      \tag{1}
$$
with all other variables free.
$$
        \operatorname{im} F_n=\begin{cases}
                 \mathbf Z & n\in A,\\
                 \mathbf N & n\notin A .
             \end{cases}                                             \tag{2}
$$
Here $0\in\mathbf N$. For $n\notin A$, $F_n$ is coercive on the feasible integer points with unique minimizer the origin. All conclusions hold on the boundary $t=X^2+M^2$ too. At every fixed feasible **real** triple $(X,M,t)$ the quadratic part in the remaining variables is positive definite.

In particular zero attainment for $F_n+1$, unboundedness below for $F_n$ and failure of the origin to minimize $F_n$ are c.e.-complete for complete $A$. The moving square has no dependence on $X,M,t$. Substitution of the boundary gives the same dichotomy for a quartic with a fixed top, quadratic in all but two variables jointly.

The construction uses a budget on the passive integer variables. It makes no reduction to few unrestricted integer unknowns for an ordinary polynomial equation. For comparison the [eight-square construction](eight-guard.md#eight-squares-and-one-fixed-negative-square) achieves unboundedness on a single affine ray. Here the base must escape.

## Reading a tuple from two integers

Take a fixed polynomial $P$ with integral coefficients such that
$$
 n\in A\quad\Longleftrightarrow\quad
 \exists a\in\mathbf Z^d,\qquad a_1=n,\quad P(a)=0 .                  \tag{3}
$$
This is the Davis–Putnam–Robinson–Matiyasevich theorem, using four squares for any nonnegative unknowns. Let $D\ge1$ bound its total degree. Define
$$
                      J=2dD+2 .
$$
For a large positive integer $\xi$ and a fixed tuple $a$ write
$$
                 M=\xi^{2J}+\sum_{i=1}^d \xi^{2(i-1)} a_i .             \tag{4}
$$
We will recover every monomial $a^\alpha$ of degree at most $D$ using equations affine linear in auxiliary integers, with coefficients polynomial in $(\xi,M)$, and one upper bound.

Introduce slots $u_\alpha$ for $1\le|\alpha|\le D$, set $u_0=1$ and write $a_i=u_{\mathbf e_i}$. For a polynomial in formal variables $T=(T_1,\ldots,T_d)$ write $[\,\cdot\,]$ for the **linear** substitution $T^\beta\mapsto u_\beta$ after expansion. Keep (4) as a linear equation in these slots. For each $\alpha\ne0$ let $i$ be its last nonzero index, $k=\alpha_i$, and introduce one independent quotient $q_\alpha$. Use the equation
$$
 \xi^{2(i-1)k}(u_\alpha+\xi^2q_\alpha)
 =
 \left[
   \left(\prod_{j<i}T_j^{\alpha_j}\right)
   \left(M-\xi^{2J}-\sum_{j<i}\xi^{2(j-1)}T_j\right)^k
 \right].                                                            \tag{5}
$$
Every monomial on the right has degree at most $D$ and uses only earlier digits.

**Decoding lemma.** Suppose $\xi\ne0$, (4) and (5) hold, and $|u_\alpha|<|\xi|/4$ for each nonconstant slot. Then $u_\alpha=a^\alpha$ for every $\alpha$.

Proceed by the last nonzero index $i$. For fixed $i$ the right side of (5) can already be evaluated at the actual earlier digits. By (4), cancelling the common power of $\xi$ gives
$$
 u_\alpha+\xi^2q_\alpha
  =\left(\prod_{j<i} a_j^{\alpha_j}\right)
                 \left(a_i+\sum_{j>i}\xi^{2(j-i)}a_j\right)^k .       \tag{6}
$$
In particular $u_\alpha\equiv a^\alpha\pmod{\xi^2}$. For fixed last index take the slots in increasing total degree. The degree-one assertion is the definition. At higher degree $u_\alpha-u_{\alpha-\mathbf e_i}a_i$ is a multiple of $\xi^2$ of absolute value less than $|\xi|/4+\xi^2/16<\xi^2$, so vanishes. This proves the lemma.

Conversely, on any fixed signed tuple, (4) and $u_\alpha=a^\alpha$ give integral $q_\alpha$ by (6). As $\xi\to+\infty$ these quotients are $O_a(\xi^{2(d-1)D})$. Also $M-\xi^{2J}=O_a(\xi^{2(d-1)})$. Thus the expression
$$
 \mathcal N=\xi^2+4(M-\xi^{2J})^2
       +\sum_{1\le|\alpha|\le D}
               \left(u_\alpha^2+q_\alpha^2+256(\xi^{J-1}u_\alpha)^2\right)
                                                                         \tag{7}
$$
is $o(M)$ on these codes. The strict inequality $J>2(d-1)D$ is useful here. Include the additional equation $\xi[P]=0$, so that the test also vanishes at the origin. All equations (4), (5) and $\xi[P]=0$ have the stated affine linear dependence on $u_\alpha,q_\alpha$.

## Realizing the test by one cubic

The seven-square construction used [a large monic root](eight-guard.md#recovering-all-the-integer-products) to make the table arithmetic exact. Here the offset $\xi^{2J}$ in (4) gives the needed size comparison itself.

Use active variables $Y=(X,M)$ and write $m=M^2+1$. The intended value of $X$ is $m\xi$. Let the starting symbols $v$ be the literal constant $1$ and all $u_\alpha,q_\alpha$ for $\alpha\ne0$. Introduce one slot $w_{i,j,v}$ for each needed $\xi^i M^j v$, including $w_{0,0,v}=v$ and $w_{1,0,1}=\xi$. The slot $w_{0,0,1}$ is the constant $1$, not a variable. Use a finite rectangle of indices $0\le i\le I$, $0\le j\le K$ containing all expressions below, with $I\ge 3J+1$. Include one additional slot $p_{i,j,v}$ per first-index step $i\to i+1$, intended to hold $M w_{i+1,j,v}$. Write $w$ for the entire vector including these additional slots. For every slot $v'$ take a column $Z_{\cdot,v'}$ with two independent integer entries.

Let $\mathcal L$ consist of the following affine linear forms, called reports.

1. For every available step in the first index use
   $$
       p_{i,j,v}-Z_{2,w_{i+1,j,v}},\qquad
       Z_{2,p_{i,j,v}}+w_{i+1,j,v}-Z_{1,w_{i,j,v}} .                     \tag{8}
   $$
2. For $i=0,J$ and every available step in the second index use
   $$
                      w_{i,j+1,v}-Z_{2,w_{i,j,v}} .                   \tag{9}
   $$
3. Write (4), (5) and $\xi[P]=0$ as expressions equal to zero. For each include both the expression itself and its product by $\xi^J$, expanded and read linearly on the slots. For example multiplying a term by $\xi^J$ just shifts the first index by $J$.

Separately use the single moving report
$$
                 \ell_n=w_{J,0,u_{\mathbf e_1}}-n w_{J,0,1} .         \tag{10}
$$
Let $\widehat{\mathcal N}$ be (7) with $\xi^{2J}$ replaced by $w_{2J,0,1}$ and $\xi^{J-1}u_\alpha$ by $w_{J-1,0,u_\alpha}$. These replacements are made inside the squares. With four fresh variables $r$ define
$$
\begin{aligned}
 \mathcal E_n
 &= t\|w\|^2-2Y^t Z w+\|Z\|_F^2+\|\mathcal L\|^2+\ell_n^2\\
 &= (t-\|Y\|^2)\|w\|^2+\|Z-Yw^t\|_F^2+\|\mathcal L\|^2+\ell_n^2,\\
 F_n&=128^2\mathcal E_n+\widehat{\mathcal N}+\|r\|^2-M .               \tag{11}
\end{aligned}
$$
The first line shows that this is a cubic of the required form with $L_1,L_0$ the two slots of (10) multiplied by $128$. The second line gives a sum of nonnegative errors on (1). In particular the origin has value zero. In the reports of (5) every term at the origin vanishes, since $k>0$ and the only constant slot is $w_{0,0,1}$. The factor $\xi$ multiplying $[P]$ deals with a possible nonzero constant term of $P$.

## Why a low value forces exact arithmetic

Suppose $M\ge1$ and $F_n\le M$. This includes every nonpositive value with $M>0$, and also any fixed sublevel as $M$ tends to infinity. Put $b=\sqrt M/64$. We have
$$
     \sqrt{\mathcal E_n}\le b,\qquad |\xi|\le\sqrt{2M},\qquad
                         |M-w_{2J,0,1}|\le\sqrt{M/2}.                 \tag{12}
$$
Every report and every error $Z_{i,v'}-Y_i v'$ is bounded in absolute value by $b$. In (8) the error in $p_{i,j,v}$ is at most $2b$. After multiplying that error by $M$ the second report and its two table entries add at most $3b$. Thus
$$
            |m w_{i+1,j,v}-X w_{i,j,v}|\le(2M+3)b\le5Mb .             \tag{13}
$$

First recover the powers $w_{i,0,1}=\xi^i$. Writing $e=X-m\xi$, the initial edge gives $|e|\le5Mb$. Suppose the current slot at index $i$ is correct. For $i>0$ we have already obtained $|e\xi^{i-1}|\le5Mb$ on the preceding edge. Thus $|e\xi^i|\le5Mb\sqrt{2M}$, also valid at $i=0$. By (13),
$$
          |m(w_{i+1,0,1}-\xi^{i+1})|
                              \le5Mb(1+\sqrt{2M})<m .
$$
The next slot is integral and therefore exact. Equation (13) now improves the estimate to $|e\xi^i|\le5Mb$. This proves the induction through the full row.

We obtain $|M-\xi^{2J}|\le\sqrt{M/2}$, so
$$
                         |\xi|^J>\sqrt M/2 .
$$
In particular $\xi\ne0$. Since $|e\xi^{3J}|\le5Mb< M^{3/2}/8$, the integer $e$ vanishes. Thus $X=m\xi$. By (13) and $5Mb<m$, all first-index steps now multiply by $\xi$ exactly, regardless of the size of the starting values.

For the second-index step use the report with $i=J$ in (9). The integer $w_{0,j+1,v}-M w_{0,j,v}$ multiplied by $\xi^J$ has magnitude at most $2b$, hence is zero. Every $w_{i,j,v}$ now has its intended value. Likewise the shifted reports of step 3 and (10) give (4), (5), $\xi[P]=0$ and $a_1=n$ exactly. We do not need equality in the auxiliary $p_{i,j,v}$ or in every table entry.

Finally $\widehat{\mathcal N}=\mathcal N\le2M$ implies
$$
                   |u_\alpha|
        \le \frac{\sqrt{2M}}{16|\xi|^{J-1}}
        <\frac{|\xi|}{4}.
$$
By the decoding lemma, $P(a)=0$. This proves $n\in A$.

## The image and the fixed-base quadratic form

On $n\in A$ take the tuple in (3) and let $\xi$ tend to positive infinity in (4). Evaluate all slots exactly and put $X=m\xi$, $t=X^2+M^2$, $Z=Yw^t$, $r=0$. Then $\mathcal E_n=0$ and $F_n=\mathcal N-M$ tends to minus infinity by (7). The four free squares add any nonnegative integer, proving (2) on these inputs.

On $n\notin A$, $M>0$ forces $F_n>M$ by the low-value argument, and $M<0$ forces $F_n\ge -M$. If $M=0$ and $F_n=0$, all squared terms must vanish. Thus $\xi,u_\alpha,q_\alpha,r$ are zero and the first edge at the constant forces $X=0$. The constant slot gives $t=0$, so all table entries vanish. Equations (8) and (9) set all remaining slots to zero. Varying the four squares at this point gives precisely the nonnegative integers.

For coercivity fix an upper bound on $F_n$ on a negative input. Both signs of $M$ are bounded. Hence (11) bounds $\mathcal E_n$, $\xi,u_\alpha,q_\alpha,r$. The first edge and the constant give a bound on $X$, and then (11) bounds $t$. Each report and every table error is bounded. At $i=0$ the rows (9) now bound all the $w_{0,j,v}$ by induction from the starting slots. Since $M^2+1\ge1$, the estimate in (13) with $(2|M|+3)\sqrt{\mathcal E_n}$ on the right then bounds all the remaining indexed slots. Equations (8) bound the $p_{i,j,v}$ and the table errors bound $Z$. Thus each sublevel on these integer points is bounded.

At a fixed feasible real base, test the quadratic part of (11) by replacing the constant slot by zero and discarding constant offsets in the squared affine readings, including $M$ inside (7). All summands are nonnegative. A null vector has zero starting slots and $r=0$ by (7), and zero table error. The homogeneous rows (9) and then (8) give every slot zero, using $M^2+1\ne0$. Thus the quadratic part is positive definite even on the boundary.

## Separate convexity and a fixed polynomial

This gives a sharp threshold for quadratic minimization with polynomial parameters.

* For **one** integer parameter and any polynomial dependence of a rational quadratic on that parameter, minimizing over the parameter and the entire auxiliary integer lattice is [decidable with an eventual formula for each fibre](../../09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/one-square.md#a-quadratic-family-in-one-integer-parameter).
* For **two** parameters it is already undecidable when the dependence is quadratic, even with positive definite quadratic parts separately in **both** blocks at every real choice of the other.

Indeed on substituting $t=X^2+M^2$, the top degree four of (11) is exactly
$$
                 128^2 (X^2+M^2)\sum_{w_j\ne w_{0,0,1}} w_j^2 ,
$$
where the sum omits the literal constant slot. For fixed passive variables the quadratic part in $(X,M)$ dominates $128^2(X^2+M^2)$ because that constant is one. The reverse definiteness was just proved. The objective is a sum of squares of bilinear or affine expressions minus $M$, with **one** changing linear square. The cubic on the epigraph itself has the [same sharp threshold](../../09-Cubic-Integer-Minimization/Arbitrary-Rank/curved/one-square.md#the-one-square-theorem).

One may instead delete the moving square and impose the single homogeneous linear equation $\ell_n=0$. All realizing witnesses above already have this property. Thus a single **fixed** objective on the fixed region (or the fixed quartic on the full lattice) has the same image dichotomy on these hyperplane sections. This is a restriction of the input lattice, and says nothing about nonrecursiveness of the unrestricted image of that one polynomial.
