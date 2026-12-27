# A cubic on one ordinary paraboloid with one free coordinate

**Jason Gray and Nick Etz · Eidetic Arithmetic**

27 December 2026 · Research draft with OpenAI Codex assistance in proof and exposition · [Arithmetic checks](check_one_free_hard.py)

## One free coordinate suffices

**Theorem.** For every computably enumerable set $A\subseteq\mathbb N$ there are a fixed dimension, an integral cubic $F$ and two integral linear forms $L_1,L_0$ in the base coordinates $z$ such that
$$
                  F_n=F+(L_1-nL_0)^2
$$
has the following image on the integer points of $H\ge\|z\|^2$ with **one** free coordinate $U$.
$$
             \operatorname{im} F_n=
             \begin{cases}
                \mathbb Z & n\in A,\\
                \mathbb Z_{\ge0} & n\notin A .
             \end{cases}                                             \tag{1}
$$
The same statements hold on the boundary $H=\|z\|^2$. For $n\notin A$ the objective is coercive on the feasible lattice and the origin is its unique minimizer. For $n\in A$ an integral polynomial path of degree at most sixteen on the boundary gives values tending to minus infinity. On every input the objective tends to positive infinity along every nonconstant feasible straight ray. It is strictly increasing in $H$ and has constant strictly positive second derivative in $U$.

This gives the sharp threshold in the dimension of the span of the recession cone. [One recession ray](one-ray.md#one-inequality) permits exact minimization. Here the span has dimension two. In particular unboundedness below, failure of the origin to minimize, and zero attainment for $F_n+1$ are c.e.-complete for complete $A$.

In the [two-coordinate construction](two-free.md#paying-for-a-vector-and-one-row), one square pays for the fourth power of a vector norm and another leaves a sum of squared minors. We keep the fourth power. A cubic pairing with a vector and a matrix turns it into a test that the matrix records a scaled table of products. One trace identifies the scale, and one integer entry of the table fixes the denominator for all the others.

## The cubic identity

Take vectors $x,u$ of length $k$, arbitrary $k\times k$ matrices $Y,W$, and a vector $r$ of length four. Norms on matrices are Frobenius norms. Write
$$
 \begin{gathered}
 v=(x,Y),\qquad w=(u,W),\qquad z=(v,w,r),\\
 a=\|x\|^2,\qquad b=\|Y\|^2,\qquad Y_s=(Y+Y^t)/2,\qquad
 B(v)=(Y_s x,xx^t/2).
 \end{gathered}
$$
The following cubic has integer coefficients.
$$
 E=H(1+\|v\|^2)-\|z\|^2+U^2-2U\,v^tw+3\|w\|^2-6w^tB(v).
                                                                    \tag{2}
$$
Here inner products concatenate all entries. Completing squares gives
$$
 \begin{aligned}
 E={}&(H-\|z\|^2)(1+\|v\|^2)+\|r\|^2\|v\|^2+(U-v^tw)^2\\
     &+\|v\wedge w\|^2+3\|w-B(v)\|^2\\
     &+(a/2-b)^2+3\big(ab-\|Y_s x\|^2\big).                         \tag{3}
 \end{aligned}
$$
Indeed the squared minors sum to $\|v\wedge w\|^2=\|v\|^2\|w\|^2-(v^tw)^2$, and the last line is $\|v\|^4-3\|B(v)\|^2$. It is nonnegative since $\|Y_s x\|\le\|Y_s\|\|x\|\le\|Y\|\|x\|$.

At zero cost with $v\ne0$, the minors require $w=Tv/2$ for some real $T$. The matrix block of $w=B(v)$ gives $TY=xx^t$. The norm condition $a=2b$ then gives $T^2=2a$ and $T=2\operatorname{tr}Y$. Thus the linear equation $W_{00}=\operatorname{tr}Y$ forces $Y_{00}=1$. In particular $T=x_0^2$, and the entries of $Y$ are the products of the integers in its first column. The proof below recovers these products in a specified block even when the cost grows.

## The equations and the objective

By the Davis–Putnam–Robinson–Matiyasevich theorem, four squares and a variable for each intermediate product, take a finite system of integral quadratic equations on signed integers $p=(p_1,\ldots,p_d)$, $d\ge1$, whose solutions with $p_1=n$ exist exactly for $n\in A$. Homogenize with index zero and read the quadratics as integral linear forms $\ell_j$ on a matrix. Thus with $p'=(1,p)$ the equations are
$$
                  \ell_j(p'(p')^t)=0\quad\text{for every }j.           \tag{4}
$$
Use $k=2d+9$ and index the coordinates by zero, the $d$ data indices, four further indices $I$, and $d+4$ padding indices, in order. The forms $\ell_j$ ignore all entries outside the block from zero through $d$. Let $c\ge1$ be an integer bounding the sum of absolute coefficients of each $\ell_j$. Put $M=10^5(1+k+c)$ and set
$$
 \begin{aligned}
 G_n={}&E+(W_{00}-\operatorname{tr}Y)^2+
          \sum_j\ell_j(W)^2+(W_{10}-nW_{00})^2,\\
 F_n={}&M^2 G_n+\sum_{i=1}^d Y_{i0}^2+
                        \sum_{i\in I}Y_{i0}^2+\|r\|^2-x_0 .         \tag{5}
 \end{aligned}
$$
The only varying term is the square with $L_1=MW_{10}$ and $L_0=MW_{00}$.

## Recovering the scale

Work at a feasible integer point with $R=\|v\|\ge1$. Suppose that $G_n\le\epsilon^2$ for $0\le\epsilon\le 2R/M$. Define
$$
               T=2v^tw/R^2,\qquad \tau=|T|.
$$
The squared minors in (3) are $R^2\|w-Tv/2\|^2$. The second and third lines of (3) give
$$
 \|2w-Tv\|\le 2\epsilon/R,\qquad
 \|TY-xx^t\|\le4\epsilon,\qquad
 |a/2-b|\le\epsilon .                                                \tag{6}
$$
For the middle estimate use $\|2W-xx^t\|\le2\epsilon/\sqrt3$. Since $R^2=a+b$ and $\epsilon\le10^{-4}R^2$, we have
$$
   0.6R^2\le a\le0.7R^2,\qquad 0.3R^2\le b\le0.4R^2 .
$$
Taking norms in (6) gives $|\tau\sqrt b-a|\le4\epsilon$, so $R/2\le\tau\le2R$. Moreover
$$
  |T^2-2a|\le
  \frac{4\epsilon(\tau\sqrt b+a)+2a\epsilon}{b}\le50\epsilon .
$$
Taking traces in (6) now gives
$$
   |T-2\operatorname{tr}Y|\le(50+8\sqrt k)\epsilon/\tau .
$$
The first square after $E$ in (5) therefore gives
$$
    |T(Y_{00}-1)|\le 2\epsilon/R+2\epsilon+
                       (50+8\sqrt k)\epsilon/\tau < \tau .
$$
By integrality $Y_{00}=1$. In particular
$$
                         |T-x_0^2|\le4\epsilon .                     \tag{7}
$$

The reports on $W$ give exact equations on $Y$. In fact
$|T\ell_j(Y)|\le2\epsilon+2c\epsilon/R<\tau$ by (6), so $\ell_j(Y)=0$. To see this uniformly for the moving report, note that $|W_{00}|\ge\tau/2-\epsilon/R\ge R/6$ and $|W_{10}|\le\tau R/2+\epsilon/R\le 2R^2$. Thus $|W_{10}-nW_{00}|\le\epsilon$ implies $n\le18R$. Consequently
$$
        |T(Y_{10}-n)|\le 2\epsilon+2(1+n)\epsilon/R
                        \le40\epsilon<\tau .
$$
This proves $Y_{10}=n$ for every input.

## Exact products at every sufficiently low value

Suppose $x_0\ge1$ and $F_n\le x_0$. Take $\epsilon=\sqrt{2x_0}/M$ in the preceding estimates, which apply since $R\ge x_0$. By (7), $T\ge x_0^2/2$. Write $p_i=Y_{i0}$ for $0\le i\le d$, so $p_0=1$, $p_1=n$ and $|p_i|\le 2\sqrt{x_0}$ by (5). Set
$$
     e_{ij}=x_i x_j/T-Y_{ij},\qquad
     |e_{ij}|\le e=8\epsilon/x_0^2 < 1/2 .
$$
For all $0\le i,j\le d$ we have
$$
    Y_{ij}+e_{ij}=\frac{(p_i+e_{i0})(p_j+e_{j0})}{1+e_{00}} .
$$
Subtract $p_i p_j$. The absolute error in $Y_{ij}$ is at most
$$
    2(4\sqrt{x_0}+e+4x_0)e+e\le20x_0e
                  =160\epsilon/x_0<1 .
$$
Thus $Y_{ij}=p_i p_j$ throughout the required block. Since every $\ell_j(Y)$ vanishes, (4) holds, proving $n\in A$.

## Coercivity and the two images

If $n\notin A$, then $F_n>x_0$ for $x_0\ge1$, while $F_n\ge-x_0$ always. In a fixed sublevel this bounds $x_0$, hence also $G_n$ and $\|r\|$. If $R$ were unbounded we could apply (6) and (7) with a fixed $\epsilon$ bounding $\sqrt{G_n}$ for all sufficiently large $R$. This contradicts $\tau\ge R/2$. Now (3) bounds $w$ through $B(v)$ and then bounds $U,H$. Every sublevel on this lattice is finite.

At value zero on such an input we have $x_0=0$, $r=0$ and $G_n=0$. If $v\ne0$, (7) with $\epsilon=0$ contradicts $\tau\ge R/2$. Hence $v=0$, and (3) forces $w=0$, $U=H=0$. The origin works. On every input, keeping $v=w=0$ and $U=0$ while taking $H=\|r\|^2$ gives every nonnegative integer by four squares.

Now let $n\in A$, fix a tuple $p$ in (4) with $p_1=n$, and take integers $K>0$ and
$$
                   h=(1,p,q,s),\qquad \|h\|^2=2K^2,
$$
where $q$ has four entries and $s$ has $d+4$. Use
$$
 \begin{gathered}
   x=2Kh,\quad Y=hh^t,\quad w=2K^2v,\quad r=0,\\
   U=v^tw,\qquad H=\|z\|^2 .                                        \tag{8}
 \end{gathered}
$$
Here $B(v)=2K^2v$, $a=2b$ and $\|Y_sx\|^2=ab$. Also $W_{00}=2K^2=\operatorname{tr}Y$, and all the remaining reports vanish by (4). Thus
$$
                    F_n=\|p\|^2+\|q\|^2-2K .                         \tag{9}
$$
For any target $m\in\mathbb Z$ choose $K$ sufficiently large. The required norms
$$
       \|q\|^2=m+2K-\|p\|^2,\qquad
       \|s\|^2=2K^2-1-m-2K
$$
are nonnegative integers and available by four squares. This proves (1).

For a polynomial path take $q=0$,
$$
             K=1+\|p\|^2+t^2,\qquad s=(t,p,t,K,K-1).
$$
Indeed $\|h\|^2=2K-1+K^2+(K-1)^2=2K^2$. Formula (9) tends to minus infinity as the integer $t$ grows. In (8), $v,w,U,H$ have degrees at most $4,8,12,16$ respectively.

Finally every feasible straight ray has constant $z$. A nonzero slope in $U$ gives positive quadratic growth. Otherwise $H$ must increase, with strictly positive coefficient $M^2(1+\|v\|^2)$. This proves the theorem. $\square$

One may delete the moving square and impose $W_{10}=nW_{00}$ as a homogeneous linear restriction. All the lifts already satisfy it. Thus a single fixed objective on these moving lattice sections has the same dichotomy.
