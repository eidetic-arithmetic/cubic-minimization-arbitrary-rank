# A fixed cubic with a nonrecursive scalar image and finite fibres

**Jason Gray and Nick Etz · Eidetic Arithmetic**

27 December 2026 · Research draft with OpenAI Codex assistance in proof and exposition · [Exact checks](check_scalar_image.py)

## Each negative target names at most one input

Let $A\subseteq\mathbb N$ be computably enumerable. Put
$$
                  a_j=2^{2^j},\qquad n_j=a_j^2,\qquad j\ge0 .
$$

**Theorem.** There are a fixed dimension, a fixed integral cubic $F(z,U,H)$ and a fixed odd integer $M>1$ for which the following is the exact integer image on **both** $H\ge\|z\|^2$ and $H=\|z\|^2$, with just one free coordinate $U$.
$$
    \mathbb Z_{\ge0}\ \cup\
    \bigcup_{j\in A}\{M^2s^2-n_j:\ s\in\mathbb Z,\ M|s|<a_j\}.       \tag{1}
$$
Every integer fibre is finite. The origin is the only zero. The cubic has positive vertical derivative and constant positive second derivative in $U$. Along every nonconstant polynomial lattice path feasible on a tail its value tends to positive infinity.

In particular $-n_j$ is represented exactly when $j\in A$. For every nonempty proper $A$, the image and $A$ are many-one equivalent. For a complete $A$ this gives a **single c.e.-complete scalar image** with $|F|$ coercive on the lattice, even though $F$ is unbounded below. There is no computable bound in the target on the size of a smallest preimage for such a cubic. On the boundary, substitution of $H=\|z\|^2$ gives the same conclusion for one integral quartic on an unrestricted lattice.

The [linear optimization proof](Zero-Cost.tex#L371) recovered a circuit at low values. To distinguish individual scalar values one must also control the cost of a perturbation above a genuine circuit. The key is to read the parallel multiplier twice, at a unit entry and at an intermediate entry growing as the square of the input norm. This recovers a whole vector exactly. A large diagonal entry then determines the multiplier. Just one square is left free.

## A rigid range for the trace identity

Take any finite system of integral quadratic equations on signed integers $p=(p_1,\ldots,p_d)$ with a flag coordinate required to equal one. Here $d\ge1$. Put $k=2d+3$. We use the [one-free-coordinate identity](one-free-hard.md#the-cubic-identity), including the four extra coordinates $r$, and the [two final padding entries](Zero-Cost.tex#L398). Write
$$
 \begin{gathered}
 x,u\in\mathbb Z^k,\quad Y,W\in\mathbb Z^{k\times k},\quad
 v=(x,Y),\quad w=(u,W),\quad z=(v,w,r),\quad r\in\mathbb Z^4,\\
 Y_s=(Y+Y^t)/2,\quad B(v)=(Y_s x,xx^t/2),\quad
 R=\|v\|,\quad D=\|Y\|^2,\quad A_x=\|x\|^2 .
 \end{gathered}
$$
Use the ordinary Euclidean norm on all entries. The integral cubic
$$
 E=H(1+R^2)-\|z\|^2+U^2-2U v^tw+3\|w\|^2-6w^t B(v)
$$
has the identity
$$
 \begin{aligned}
 E={}&(H-\|z\|^2)(1+R^2)+\|r\|^2R^2+(U-v^tw)^2+\|v\wedge w\|^2\\
 &+3\|w-B(v)\|^2+(A_x/2-D)^2+3(A_xD-\|Y_sx\|^2).                 \tag{2}
 \end{aligned}
$$
Every term on the right is nonnegative on the real epigraph.

Use indices $0$, two blocks of length $d$, and $b,c$ in order. Write $h_i=Y_{i0}$ and read $p$ from the first block of $h$. Let $L(Y)$ be the list of homogeneous linear residuals for the circuit, replacing $1,p_i,p_ip_j$ by $Y_{00},Y_{i0},Y_{ij}$ in the first block with index zero. Include equality of the two data blocks of $h$ and the relations
$$
           h_b=Y_{00}+\sum_{i=1}^d Y_{ii},\qquad h_c=h_b-Y_{00}.
$$
For $C$ the greatest sum of absolute coefficients in a row of $L$, set
$$
 \begin{gathered}
 P=1+\|p\|^2,\qquad M=10^6(1+k+C)+1,\\
 G=E+(W_{00}-\operatorname{tr}Y)^2+\|L(W)\|^2+(x_0-2h_b)^2 .      \tag{3}
 \end{gathered}
$$

**Rigidity lemma.** At any feasible integer point with $R\ne0$ and $M^2G\le P$, the circuit holds and
$$
 \begin{gathered}
 h=(1,p,p,P,P-1),\qquad Y=hh^t,\qquad x=2Ph,\qquad
 w=2P^2v,\qquad r=0,\qquad H=\|z\|^2,\\
                     G=(U-v^tw)^2.                                 \tag{4}
 \end{gathered}
$$
Conversely (4) gives this cost on every signed solution for every $U$. Indeed $\|h\|^2=2P^2$, $B(v)=2P^2v$ and $W_{00}=2P^2=\operatorname{tr}Y$ there.

### From the corner to the intermediate entry

Put $\epsilon=\sqrt G\le\sqrt P/M\le 2R/M$ and $T=2v^tw/R^2$. The [scale estimates](one-free-hard.md#recovering-the-scale), using only (2), the trace square and the fixed reports, give
$$
 \begin{gathered}
 \|2w-Tv\|\le2\epsilon/R,\qquad
 \|TY-xx^t\|\le4\epsilon,\qquad R/2\le |T|\le 2R,\\
 Y_{00}=1,\qquad L(Y)=0,\qquad |T-x_0^2|\le4\epsilon .
 \end{gathered}                                                     \tag{5}
$$
Here the coefficient bound is at most $C$ and $M$ exceeds the bound used in those estimates. In particular $T>0$. With $\theta=4\epsilon/T\le 16/M$ the errors $e_{ij}=x_i x_j/T-Y_{ij}$ have absolute value at most $\theta$. Thus
$$
 Y_{ij}+e_{ij}=\frac{(h_i+e_{i0})(h_j+e_{j0})}{1+e_{00}},\qquad
 |Y_{ij}-h_i h_j|\le3\theta(2+h_i^2+h_j^2).                         \tag{6}
$$
For the inequality, expand the numerator, use $1-\theta$ in the denominator and $2|h_i h_j|\le h_i^2+h_j^2$.

Write $K=h_b$. The first block of diagonal entries gives
$|K-P|\le6k\theta P<P/2$. The $bb$ entry now gives
$|Y_{bb}-K^2|\le6\theta(1+K^2)<K^2/2$. Hence
$$
               R\ge P^2/8,\qquad \theta\le 64/(M P^{3/2}).
$$
For both data blocks and index zero, the right side of (6) is at most $768/M<1$. These products are exact. We obtain the circuit, $K=P$, $h=(1,p,p,P,P-1)$ and $P\ge2$ by the flag.

### From one exact multiple to the entire vector

Let $t=W_{00}$. Apply the first inequality of (5) at the corner and at $b0$ to get
$$
            |W_{b0}-Pt|\le (1+P)\epsilon/R\le 16/(M\sqrt P)<1.
$$
Thus $W_{b0}=Pt$. Each minor against that position now gives
$$
                  P|w_i-tv_i|\le\epsilon<P ,
$$
so $w=tv$ and $T=2t$ exactly. The first two terms of (2) give $H=\|z\|^2$ and $r=0$ since $\epsilon<R$.

For the scale, summing (6) gives
$$
    |\operatorname{tr}Y-2P^2|\le6\theta(k+2P^2)
                      \le384(k+2)\sqrt P/M.
$$
Since $|t-\operatorname{tr}Y|\le\epsilon$ and (5) holds,
$$
              |x_0^2-4P^2|\le (6+768(k+2))\sqrt P/M<\sqrt P .
$$
The adjacent squares and $|x_0-2P|\le\epsilon$ force $x_0=2P$. The matrix block of $w-B(v)$ in (2) gives
$$
              |tY_{ij}-x_i x_j/2|\le\epsilon .
$$
At $00$ this yields $|t-2P^2|\le\epsilon$. At each data position $i0$ it gives
$$
          P|x_i-2Pp_i|\le(1+|p_i|)\epsilon\le 2P/M<P .
$$
Hence every such $x_i$ is exact. Choose $i$ with $p_i^2\ge (P-1)/d\ge P/(2d)$. The diagonal test at $ii$ reads
$$
                   |t-2P^2|p_i^2\le\epsilon<p_i^2 ,
$$
which fixes $t=2P^2$. Now the $i0$ tests give $x_i=2Ph_i$ even at the padding indices. Every remaining entry satisfies $2P^2|Y_{ij}-h_i h_j|\le\epsilon$. This proves (4). $\square$

## Coding with one remaining square

Apply [OpenAI's single-fold theorem over the natural numbers](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Single-fold-Diophantine-representations-September-24-2026/build/main.tex#L41-L64) to the c.e. set $\{n_j:j\in A\}$. Keep the input $n=p_1$ as a coordinate. Require each natural variable to be a sum of four integer squares, introduce one new slot per arithmetic operation, and add the flag. The resulting signed quadratic circuit has finitely many signed solutions for each $n$, because every natural variable has only finitely many four-square representations and all intermediate values are determined. Define
$$
                        F=M^2G+\|r\|^2-p_1.                           \tag{7}
$$

At $R=0$, we have $p=0$. The terms $3\|w\|^2$, $U^2$, height slack and $\|r\|^2$ force the origin at zero. Setting $v=w=0$, $U=0$ and $H=\|r\|^2$ realizes all nonnegative integers. At $R>0$ a nonpositive value implies $M^2G\le p_1\le P$. By the lemma the value is precisely $M^2s^2-n_j$ with $j\in A$ and $s=U-v^tw$. Conversely every such value occurs on the boundary. Since $M>1$ is odd, $M|s|=a_j$ is impossible. This proves (1) and uniqueness at zero. The derivatives follow from the displayed cubic.

A negative value $-q$ from index $j$ satisfies
$$
                     2a_j-1\le q\le a_j^2 .
$$
These intervals are disjoint since $a_{j+1}=a_j^2$. A finite search determines the only possible $j$, if any. Test that $a_j^2-q$ is $M^2$ times an integer square. If so, ask whether $j\in A$. In a many-one reduction use fixed positive and negative instances of $A$ for the immediate yes and no cases. In the reverse direction use $j\mapsto -n_j$. Here the index and natural auxiliary tuple are unique. There can be several signed four-square decompositions and two signs of a nonzero residual $s$. A computable size bound on one witness per represented target would allow finite search, impossible for nonrecursive $A$.

### Finiteness even at positive targets

Fix $L\ge0$ and suppose $|F|\le L$. Along any sequence with $R\to\infty$, $P$ must tend to infinity. Otherwise on a subsequence with bounded $P$ we have bounded $G$ by (7), so (5) and (6) apply with $\theta\to0$. They give bounded $h_b$, hence bounded $h$ and $Y$. The term $(A_x/2-D)^2$ then bounds $x$ as well. This contradicts $R\to\infty$.

Thus $M^2G\le L+\sqrt P\le P$ eventually. The lemma applies, so
$$
               |F|=\big|a_j-M|s|\big|\,(a_j+M|s|)\ge a_j .
$$
This bounds $j$ and leaves finitely many signed tuples, a contradiction. With $R$ bounded, (7) bounds $G$ and $\|r\|$, then (2) bounds $w,U,H$. Every such strip is finite.

Finally, if a polynomial lattice path is feasible and has $F$ bounded above on a tail, then either $R$ stays bounded, forcing the path constant by the same estimates, or $R\to\infty$. In the latter case the same upper bound argument gives $P\to\infty$ and (4) on the tail. The polynomial $p_1$ takes values among the $n_j$. If nonconstant it eventually increases with ratio tending to one, impossible for these values. A constant input leaves finitely many tuples, again impossible. A univariate polynomial which fails to tend to positive infinity is bounded above on a tail. This proves the path assertion. $\square$

The construction uses many squared coordinates. In the [rank-two table](Zero-Cost.tex#L101) a perturbation of the final unused row adds a sum of many squares, which can erase all the omissions between the chosen levels. The next question is how far one can reduce the quadratic rank while retaining a fixed nonrecursive scalar image.
