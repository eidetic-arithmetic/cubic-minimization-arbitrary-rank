# Seven squares in the paraboloid, eight for a negative affine ray

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [The rectangular table](rectangular.md#a-rectangular-table) · [The nine-square objectives](paraboloid.md#the-two-verdicts) · [Exact checks](check_eight_guard.py)

## The integer image and coercivity

**Theorem.** Fix a computably enumerable $A\subseteq\mathbf N$. There is a fixed dimension and a family of integral cubics $J_n$ with a common homogeneous cubic part. All coefficients are polynomials in $n$. On the integer points of the fixed convex region
$$
                    t\ge X_1^2+\cdots+X_6^2+M^2                         \tag{1}
$$
with all other variables free, the image is
$$
             J_n(\mathbf Z\text{ in (1)})=
             \begin{cases}\mathbf Z&n\in A,\\
                            \mathbf N&n\notin A .
             \end{cases}
$$
Here $0\in\mathbf N$. In the second case the restriction is coercive and the origin is the unique minimizer. Both conclusions about the image and the unique minimum hold also on the boundary of (1), as does coercivity on negative inputs. In particular **zero attainment for $J_n+1$** and **unboundedness below for $J_n$** are each c.e.-complete for a complete $A$. No promise of real nonnegativity is made.

[With eight squares](#eight-squares-and-one-fixed-negative-square) one can require a negative affine ray at a fixed integral point of the base and retain just one fixed negative square in the quadratic part in the remaining variables.

The seven-square proof uses an inequality on the passive variables. It does not reduce the number of unrestricted integer unknowns in a single polynomial to eight. It also leaves open the corresponding rank-ten homogeneous guard in the [two-level problem](rectangular.md#keeping-all-intermediate-results-in-the-radical).

## Interpolating the second Lucas witness modulo a square

Use [Zhi-Wei Sun, *On Hilbert's Tenth Problem over the Integers with Few Unknowns*, v3, §§3–7](https://arxiv.org/pdf/2609.01594v3#page=8). We give the extra interpolation needed below. In this section $A_*,B_*,C_*$ denote the Lucas base, index and value. Write $u_j(T)$ for the sequence with initial terms $0,1$ and recurrence $u_{j+2}=Tu_{j+1}-u_j$. Use Sun's (3.1)–(3.6),
$$
\begin{aligned}
 D&=(A_*^2-4)C_*^2+4,& E&=C_*^2D\xi,& F&=4(A_*^2-4)E^2+1,\\
 G&=2(A_*+2)(A_*-2)^2 E^2-1,& \Omega&=16E,\\
 H&=C_*+(B_*-C_*)F+\Omega F y,& I&=(G^2-1)H^2+1 .
\end{aligned}                                                        \tag{2}
$$

**Lemma.** Suppose $A_*>2$ is even, $B_*>0$ is odd and $C_*=u_{B_*}(A_*)$. There are arbitrarily large positive $\xi$ such that every class modulo $\xi^2$ contains a $y$ for which $DFI$ is a square.

Use [Sun's proof of Theorem 4.1](https://arxiv.org/pdf/2609.01594v3#page=10) with an arbitrary prescribed positive divisor of $\xi$. The proof constructs $\xi$ and a positive $d$ prime to $\xi$ such that for every sufficiently large positive multiple $L$ of $d$,
$$
 j=B_*+\Omega L,\qquad
 y(L)=\frac{u_j(2G)-C_*-(B_*-C_*)F}{\Omega F}
$$
is integral, $DFI$ is square and $y(L)\equiv L\pmod\xi$. In that proof $d=\lambda/\gcd(\lambda,\Omega)$, so $\lambda\mid\Omega L$ for all these $L$.

In fact for **every** prime $p\mid\xi$ the map on these multiples is an isometry,
$$
         v_p\big(y(L')-y(L)\big)=v_p(L'-L)\qquad(L'>L).
$$
Both indices are odd, so $u_j(2G)=u_j(-2G)$. By Sun's Lemma 3.1 put $\delta=-2G-2\equiv0\pmod{\Omega\xi}$. In particular $v_p(\delta)\ge2$. For positive indices the recurrence gives the finite sum
$$
                   u_j(2+\delta)=
                  \sum_{a\ge0}{j+a\choose 2a+1}\delta^a.
$$
Indeed expand $z/((1-z)^2-\delta z)$ by powers of $\delta$. Put $h=j'-j=\Omega(L'-L)$. In the difference the term $a=0$ is $h$. By Vandermonde the difference of the binomials for $a\ge1$ is a sum of multiples of $\binom{h}{k}$ for $1\le k\le2a+1$. Since $k\binom hk=h\binom{h-1}{k-1}$, each term after multiplication by $\delta^a$ has valuation at least
$$
                  v_p(h)+2a-\lfloor\log_p(2a+1)\rfloor>v_p(h).
$$
Divide by $\Omega F$ and use $p\nmid F$ to prove the isometry.

For every $r\ge1$ the allowed multiples of $d$ meet every class modulo $\xi^r$. The induced map on the classes is well defined and injective by the isometry, hence bijective. This proves the lemma with $\xi^2$ replaced by **every** power of the same $\xi$. Taking the prescribed divisor arbitrarily large finishes the argument.

## Six signed variables and a positive budget

For input $n$ take **unchanged** the polynomials of [Sun, §6, (6.7)–(6.13) and Proposition 6.1](https://arxiv.org/pdf/2609.01594v3#page=14). The five variables of that proposition are $f,g,h,k,l$. Only the approximation uses $l$. In particular $A_*,B_*,C_*,D_0$ are independent of $l$. Use the six signed variables and the polynomial
$$
       x=(f,g,h,k,\xi,y),\qquad O(l)=O_0=\sum_{j=0}^{q} c_j l^j ,
       \qquad q\ge1
$$
with $c_j$ polynomials in $n,f,g,h,k$. The variable $l$ will be recovered from a residue. We use the following precise consequences of Sun's results.

* For $n\in A$ there are $f,g,h,k,l$ with $D_0$ square, $O(l)>0$ and $C_*=u_{B_*}(A_*)$. Conversely these conditions imply $n\in A$.
* Already $D_0$ square and $O(l)>0$ imply all hypotheses (3.10) in Sun's [Theorem 3.1](https://arxiv.org/pdf/2609.01594v3#page=8). Thus if also $\xi\ne0$ and $DFI$ is square, the Lucas equality follows.
* On a positive witness in the first bullet, $|l|\le H_0=2+(A_*C_*(b_*+2))^2$, where $b_*$ is Sun's $b$ in (2.15). Indeed Lemma 6.4 gives $b_*Yl$ within $1/2$ of one of (6.3), $b_*Y\ge1$ and $\lambda>A_*/2\ge32$ in that formula. The absolute value of either center is at most $A_*|C_*|(b_*+2)$.

Write
$$
\begin{aligned}
 \rho&=10\left(1+\sum_{j=1}^q H_0^{2j}\right),&
 d_1&=D_0,\qquad d_2=DFI,\qquad U=1+d_1^2+d_2^2,\\
 s&=\|x\|^2,& V&=4U(1+s)^{q+2},\qquad W=2U^2(1+s).
\end{aligned}
$$
Use a monic degree-four polynomial in $M$,
$$
 P(n,x,M)=
 \prod_{\epsilon_1,\epsilon_2=\pm1}
 \left(M-\xi^4\left(V^2-W+
             \epsilon_1\sqrt{d_1}+\epsilon_2 U\sqrt{d_2}\right)\right). \tag{3}
$$
It has integral coefficients by the formal sign symmetries. When $\xi\ne0$, any integer root makes $d_1,d_2$ squares. Indeed $M/\xi^4-V^2+W$ is a rational root of the monic relation-combining polynomial $J_2$ of Sun (2.9)–(2.12), hence integral, and Lemma 2.5 applies with divisor one. Equivalently, a nonzero rational signed sum of the two radicals determines each radical rationally by taking the difference of their squares. A zero sum forces $d_1=U^2d_2$, possible only with both zero. For square inputs
$$
              \sqrt{d_1}+U\sqrt{d_2}<U^2 .
$$
This follows from $U-\sqrt{d_2}\ge1$ and $\sqrt{d_1}<U$. Thus every root with $\xi\ne0$ satisfies
$$
   \xi^4\big(V^2-3U^2(1+s)\big)\le M
                 \le \xi^4\big(V^2-(1+s)\big).                       \tag{4}
$$

Allow any fixed positive integer polynomial $B(n)\ge1$ for now. Introduce passive integers $a_j,b_j$ for $1\le j\le q$. Set $a_0=1$ and require
$$
                 a_j+\xi^2 b_j=y^j,\qquad
                 R=\rho\sum_{j=0}^q c_j a_j .                         \tag{5}
$$
Define a sum of squares of affine expressions in these passive variables,
$$
 \mathcal N=B(n)^2\xi^2+s+\sum_{j=1}^q b_j^2
            +16V^2\xi^2\sum_{j=1}^q a_j^2+V^2(2R-\xi^2)^2 .           \tag{6}
$$

**Budget test.** For $M>0$, conditions (3) equal to zero, (5) and $\mathcal N\le M$ imply $n\in A$. If $n\in A$, they hold with $M-\mathcal N$ arbitrarily large.

In the first direction $\xi\ne0$ since (3) at $\xi=0$ is $M^4$. From (4), $\mathcal N<V^2\xi^4$. Hence $|a_j|<|\xi|/4$ and $0<R<\xi^2$. Put $l=a_1$. For $j\ge2$, $a_j-a_1a_{j-1}$ is divisible by $\xi^2$ by (5), and its absolute value is less than $|\xi|/4+\xi^2/16<\xi^2$. Thus $a_j=l^j$ throughout and $O(l)>0$. The square tests and Sun's reverse implication finish the proof. The same argument applies whenever $\mathcal N<V^2\xi^4$, $P=0$ and $\xi\ne0$.

In the other direction fix a positive witness from Proposition 6.1. Choose arbitrarily large $\xi$ and $y\equiv l\pmod{\xi^2}$ by the lemma and take $a_j=l^j$. The $b_j$ in (5) are integers. Both square tests hold, so take any root in (3). Here $R=\rho O(l)$ is fixed and at least $10(1+\sum a_j^2)$. By (4)
$$
\frac{M-\mathcal N}{V^2\xi^2}\ \ge\
4R-16\sum a_j^2-\frac{4R^2}{\xi^2}
 -\frac{3U^2(1+s)\xi^2}{V^2}
 -\frac{B(n)^2\xi^2+s+\sum b_j^2}{V^2\xi^2}.
$$
The last three fractions tend to zero as $\xi$ grows, uniformly in the choice of $y$. Indeed $s\ge \xi^2+y^2$ and $|b_j|\le |y|^j+|l|^j$. This proves the asserted unbounded margin.

## Recovering all the integer products

Write $P=M^4+\sum_{j=0}^3 p_j(n,x) M^j$. Take $L\ge1$ at least the largest $x$-degree in the $p_j$. If $c_{j,\alpha}(n)$ are their coefficients in $x$, use
$$
                  B(n)=256\left(1+\sum_{j,\alpha}c_{j,\alpha}(n)^2\right).
                                                                          \tag{7}
$$
This choice is made after (3), which does not use $B$. In particular $\sum |c_{j,\alpha}(n)|\le B(n)/256$. Finite sums over monomials below describe a fixed construction without a claim of small dimension.

Let $Y=(X_1,\ldots,X_6,M)$ be the seven active variables in (1). Put $m=2M+1$, which never vanishes at integral $M$. The intended relation is $X_i=m x_i$. Use a column of the rectangular table $Z$ for each slot of $w$, including the **literal constant** $w_0=1$. Let $\mathcal L$ be the list of linear or affine reports described below. The error polynomial is
$$
\begin{aligned}
 \mathcal E&=t\|w\|^2-2Y^t Z w+\|Z\|_F^2+\|\mathcal L\|^2\\
           &=(t-\|Y\|^2)\|w\|^2+\|Z-Yw^t\|_F^2+\|\mathcal L\|^2 .
\end{aligned}                                                            \tag{8}
$$
The second expression shows nonnegativity on (1). Only the first expression determines the degree. All slots other than the constant are separate ordinary integer variables, with shared names below referring to one slot.

1. Use slots $w_\alpha$ for monomials $x^\alpha$ through at least degree $L+1$, writing $x_i=w_{\mathbf e_i}$. Take enough further degrees for all expressions below. For every edge in the list report
   $$
              2Z_{7,w_{\alpha+\mathbf e_i}}+w_{\alpha+\mathbf e_i}
                                -Z_{i,w_\alpha}.                         \tag{9}
   $$
   All monomials through the chosen degree and all their predecessors suffice.
2. For any further starting slot $v$, copies of $x^\alpha v$ are formed by the same rule (9) beginning at $v$ in place of the constant. Thus a polynomial in $x$ times a passive slot can be read by a linear form. Take $a_j,b_j$ and three Horner slots $h_1,h_2,h_3$ as starting slots, with $h_4=1$ and $h_0=0$. Include the reports in (5) for the congruences, and for $0\le j<4$ include
   $$
                         h_j-Z_{7,h_{j+1}}-p_j(n,x).                    \tag{10}
   $$
   Here and below replace each polynomial in $x$ by the linear form on its monomial slots.
3. Also include each report of (5) and (10) multiplied formally by $x_i^L$, for each $1\le i\le6$. For the middle term in (10) this means $Z_{7,x_i^L h_{j+1}}$, the table entry of the corresponding copy. For every other term just use its monomial slots or copies from step 2. In (5), $R$ is an abbreviation used in (6), with no extra starting slot.

Let $\widehat{\mathcal N}$ be the **sum of squares of the linear readings** of (6), with $4V\xi a_j$ and $V(2R-\xi^2)$ each expanded before replacing monomials times slots. No square of a polynomial in active variables is needed. With four fresh integers $r$ put
$$
               J_n=128^2\mathcal E+\widehat{\mathcal N}
                                      +\|r\|^2-M .                       \tag{11}
$$
This is an integral cubic. Only the affine readings in squared terms depend on $n$. At the origin $J_n=0$. In particular all the $p_j(n,0)$ vanish by (3), and the constant term of $O(l)$ in $x$ vanishes because of the factor $f^2k^2$ in Sun (6.13).

**Exactness at a small value.** Consider $M\ge1$ and $J_n\le0$. The same argument will hold when $J_n\le C$ for any fixed $C\ge0$ and $M\ge\max(1,C)$. In both cases
$$
 \sqrt{\mathcal E}\le u:=\sqrt M/64,\qquad
 \|x\|^2\le 2M,\qquad B(n)^2\xi^2\le 2M .                              \tag{12}
$$
Every table error and report has absolute value at most $u$. Let $e_i=X_i-mx_i$. Equations (9) imply
$$
 |m w_{\alpha+\mathbf e_i}-X_i w_\alpha|\le4u .
$$
In particular $|e_i|\le4u$. We claim that all the ordinary monomial slots are exact and $|e_i x^\alpha|\le4u$ on every predecessor. For the induction assume $w_\alpha=x^\alpha$. If $\alpha\ne0$, take a predecessor of $\alpha$ and multiply its preceding bound for $e_i$ by the remaining factor of size at most $\sqrt{2M}$. This gives $|e_i x^\alpha|\le4u\sqrt{2M}$ before treating the new edge. The same weak bound holds at $\alpha=0$. Consequently
$$
       |m(w_{\alpha+\mathbf e_i}-x^{\alpha+\mathbf e_i})|
                  \le4u(1+\sqrt{2M})<m .
$$
Integrality gives equality of the slots, and the edge now gives $|e_i x^\alpha|\le4u$. This completes the induction.

Put $A_0=\max(1,|x_1|,\ldots,|x_6|)$. The preliminary Horner rows imply
$$
    |h_j-Mh_{j+1}-p_j(n,x)|\le2u .
$$
If $\xi=0$ every $p_j$ is zero. For $M\ge2$ the four rows then give $M^4\le4u M^3$, impossible. For $M=1$ they give $1\le8u$, also impossible. Hence $\xi\ne0$ and $B\le\sqrt{2M}$, in particular $M\ge2$. Summing the rows with weights $M^j$ gives
$$
    M^4\le 2 M^3\left(B A_0^L/256+2u\right).
$$
It follows that $A_0^L\ge\sqrt M$, with $A_0>1$. Choose $i$ attaining $A_0$. The bounds $|e_j x_i^L|\le4u$ force **every** $e_j=0$. Thus $X_j=mx_j$.

For any starting slot in step 2 the same edge estimate now gives exact multiplication by $x_i$ since $4u<m$. This works even for arbitrarily large starting slots. The scaled reports of step 3 make every congruence and Horner relation exact. Indeed the corresponding integer error multiplied by $x_i^L$ has magnitude at most $2u$, using one table error for the Horner product. Hence (5) holds, $P=0$ and $\widehat{\mathcal N}=\mathcal N$. Some unused entries of $Z$ may still have errors. Their nonnegative contribution in (8) is harmless because the budget test only uses an upper bound.

## The two images

If $J_n\le0$ then $M\ge0$. At $M=0$ all squares in (8) and (11) vanish. The readings give $x=b_1=\cdots=b_q=0$ and the constant column and first edges give $X=0$. Now $t=0$ by (8), all table entries vanish, and (9) gives zero in all nonconstant copies. The congruences give $a_j=0$ and (10) gives all three Horner slots zero. Also $r=0$. Thus only the origin remains. At $M>0$, exactness gives $\mathcal N\le M$, so the budget test gives $n\in A$.

Suppose $n\notin A$ and consider a fixed sublevel $J_n\le C$ with $C\ge0$. If $M$ tends to infinity, the exactness argument gives $P=0$, (5), $\xi\ne0$ and $\mathcal N\le M+C$. Then $\|x\|$ tends to infinity since finitely many integer $x$ give only finitely many roots of the monic (3). By (4) eventually $M+C<V^2\xi^4$, again forcing membership. Thus $-C\le M$ stays bounded above as well.

Now (8) and (11) bound $x,b_j,r$, every table error and every report. The first edges bound the $X_i$. Since $w_0=1$, (8) bounds $t$. With $m\ne0$, the edge estimates bound all ordinary monomial slots and all copies starting at each $b_j$. The congruence reports then bound $a_j$, and the Horner rows in descending order bound $h_j$. All remaining copies and then all of $Z$ are bounded. This proves coercivity on the integer points.

On $n\in A$, use the witnesses of the budget test with unbounded margin. Set $X_i=(2M+1)x_i$, $t=\|Y\|^2$, every slot to its computed value, $Z=Yw^t$ and $r=0$. Then $\mathcal E=0$ and (11) tends to minus infinity. Varying the four free squares adds every nonnegative integer, so the entire integer line occurs. Starting at the origin gives all nonnegative integers on the other inputs as well. These constructions use the boundary of (1).

## Eight squares and one fixed negative square

**Theorem.** On a fixed paraboloid $t\ge\|z\|^2$ with $z\in\mathbf Z^8$ and additional unrestricted integer variables, there is a cubic with fixed top and lower terms polynomial in $n$ with the following dichotomy. If $n\notin A$, the objective is coercive with unique minimum zero at the origin. If $n\in A$, it tends to minus infinity on an integral affine ray with $(z,t)$ fixed. The quadratic form in the remaining coordinates is a positive semidefinite affine pencil on the real paraboloid minus **one fixed square**.

Take [Sun, Theorem 1.1(i) and (7.1)](https://arxiv.org/pdf/2609.01594v3#page=16) in the form
$$
  n\in A\quad\Longleftrightarrow\quad
             \exists z\in\mathbf Z^8,\quad P_*(n,z)=0,\quad p=z_8\ge0 .
$$
Use [the scaled recursion (3) and estimate (4)](paraboloid.md#preventing-a-nearly-correct-calculation-from-escaping) for this polynomial with eight active coordinates. In detail, take a fixed degree bound $D\ge1$ in $z$, write $P_*=\sum c_\nu(n)z^\nu$, and set
$$
 B_*=2+\sum c_\nu(n)^2,\quad a=B_*+\|z\|^2,\qquad K=2D+19 .
$$
Here $B_*$ and $D$ are local to this proof. Use the table (8) over $Y=z$ with **variable** initial slot $k$, slots $g_0=k,\ldots,g_D=w_0$, and reports
$$
 h_{ji}-Z_{i,g_j},\quad g_{j+1}-B_* g_j-\sum_i Z_{i,h_{ji}},
 \qquad w_\nu-Z_{i,w_{\nu-\mathbf e_i}},\quad \sum c_\nu(n)w_\nu .
$$
The first two run over the $D$ steps. Use one predecessor for each nonconstant monomial in a downward closed list. Add a free slot $r$ with its own table column. Denote the resulting error (8) by $\mathcal E_*$. At any integer $z$ with $P_*(n,z)\ne0$ one has $|k|\le K\sqrt{\mathcal E_*}$. Indeed each scale step errs by at most $9a\sqrt{\mathcal E_*}$. Dividing by successive powers of $a\ge2$ and summing yields $|w_0/a^D-k|\le18\sqrt{\mathcal E_*}$. Each monomial differs from $w_0 z^\nu$ by at most $2D a^{D-1}\sqrt{\mathcal E_*}$. Since $\sum |c_\nu|\le a$ and $|P_*|\ge1$, the output report gives $|w_0/a^D|\le(1+2D)\sqrt{\mathcal E_*}$.

Now set $c=K^2+1$ and use the cubic
$$
 t^2+\|z\|^2+c\mathcal E_*+r^2+
                       (Z_{8,k}-k-Z_{8,r}-r)^2-k^2 .                \tag{13}
$$
At nonroots this dominates $t^2+\|z\|^2+\mathcal E_*+r^2$. At roots with $p\le-1$, write $d=(p-1)k-(p+1)r$, $e_k=Z_{8,k}-pk$, $e_r=Z_{8,r}-pr$. Then
$$
  e_k^2+e_r^2+(d+e_k-e_r)^2\ge d^2/3 .
$$
Thus (13) dominates $t^2+\|z\|^2+(c-1)\mathcal E_*+d^2/3+r^2-k^2$. The final binary form is positive definite since its minimum over real $r$ is $(-4p-3)k^2/(3+(p+1)^2)$ and its $r^2$ coefficient is positive. Both alternatives bound $t,z$ on any sublevel. For each fixed integral $z$ they also bound $k,r$ and every report and table error. The recursion bounds all remaining slots. At cost zero all coordinates vanish.

At a root with $p\ge0$ take $t=\|z\|^2$, $k=1+(p+1)^2$, $r=p^2-1$, and evaluate the table exactly. Then $r^2+d^2-k^2=-(4p+1)k<0$. Multiplying all passive variables by a common positive integer gives the claimed ray. Formula (8) verifies the positive semidefinite assertion before subtracting $k^2$, for every real point of the paraboloid.
