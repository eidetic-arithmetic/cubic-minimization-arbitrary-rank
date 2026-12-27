# A polynomial right inverse of sharp degree on one paraboloid

**Jason Gray and Nick Etz · Eidetic Arithmetic**

27 December 2026 · Research draft with OpenAI Codex assistance in proof and exposition · [Arithmetic checks](check_one_free_section.py)

## Degree sixteen is necessary and sufficient

Use the [one-free-coordinate cubic](one-free-hard.md#one-free-coordinate-suffices) on the integer points of $H\ge\|z\|^2$ with one free $U$. The degree of a polynomial path is the maximum degree of any coordinate, **including $H$**.

**Theorem.** In the image dichotomy for an arbitrary computably enumerable set one can require that every positive input admit a polynomial right inverse over $\mathbb Z$ of degree sixteen, taking values on $H=\|z\|^2$. On every input every real polynomial path eventually feasible on a real or integer tail and tending to minus infinity in objective has degree at least sixteen. This lower bound applies also to the unmodified cubic of the preceding paper.

There is a second family on the same set, nonnegative on the entire **real** epigraph, whose integer minimum is zero on positive inputs and one on negative inputs. In the latter case the origin is the unique integer minimizer. All assertions about the images, degrees and minima hold on the boundary as well.

In both families the dimension and cubic are fixed up to addition of the same moving linear square. In particular even a sharp degree bound for witnessing unboundedness can coexist with the absence of any computable bound on the coefficients of a shortest-degree integral witness.

## A section with integral coefficients

Keep the [notation and objective (5)](one-free-hard.md#the-equations-and-the-objective). Allow four extra padding coordinates, increasing $k$ and hence $M$ accordingly. Write $j$ for the first padding index and $y=Y_{j0}$. Replace the last term $-x_0$ of $F_n$ by
$$
                 -x_0+y+(x_0-2y)^2.                                \tag{1}
$$
Denote the resulting cubic by $D_n$. For integers, with $l=x_0-2y$, (1) is
$$
          -x_0/2+l^2-l/2\ \ge\ -x_0/2+l^2/2 .
$$
In particular if $x_0\ge1$ and $D_n\le x_0$ the same [low-value bounds](one-free-hard.md#exact-products-at-every-sufficiently-low-value) apply. The [coercivity, unique minimum and nonnegative image argument](one-free-hard.md#coercivity-and-the-two-images) for negative inputs carries over, using $D_n\ge-x_0/2$ on the opposite half. The strict ray growth is unchanged.

For a positive input take any integral solution $p$ of the quadratic equations with $p_1=n$, put $P=\|p\|^2$ and choose an integer $c\ge2$. For a target variable $m$ write
$$
 q=(m+c,0,0,0),\qquad K=P+(m+c)^2-m .
$$
Choose a constant four-vector $b$ of integers with $\|b\|^2=P+2c-3$. The padding starts with the following entries, and any unused entries are zero.
$$
                     s=(K,K-1,m+c-1,b,0,\ldots).
$$
Indeed $\|s\|^2=2K^2-1-P-\|q\|^2$. Thus $h=(1,p,q,s)$ has squared norm $2K^2$. Take the [exact lift (8)](one-free-hard.md#coercivity-and-the-two-images),
$$
                x=2Kh,\quad Y=hh^t,\quad w=2K^2v,\quad
                r=0,\quad U=v^tw,\quad H=\|z\|^2 .
$$
Now $x_0=2K$ and $y=K$, so the output is $P+\|q\|^2-K=m$. All coordinates are in $\mathbb Z[m]$. The degrees of $v,w,U,H$ are $4,8,12,16$. Running the section toward negative targets gives escape.

This construction uses the same operation as [the section at quadratic rank two](One-or-Two-Squares.tex#L308), spending one of the unused integer readings on the value. Here $x_0$ in an exact nonzero lift is even. Charging half that coordinate through a recorded entry makes the section integral coefficient by coefficient.

## Why a linear scale is impossible

Take any real polynomial path as in the theorem, and orient its parameter toward positive infinity. Write $t=x_0$. By (1) and $l^2-l/2\ge-1/16$ we must have $t\to+\infty$ and $G_n=O(t)$. The same holds without (1). Write $R=\|v\|$ and $\epsilon=\sqrt{G_n}$. Since $R\ge t$, the [scale estimates (6)](one-free-hard.md#recovering-the-scale) are valid on the tail, through the trace bound **before** using any integrality. In particular
$$
 \begin{gathered}
 |T|\asymp R,\qquad |T-2\operatorname{tr}Y|=O(\sqrt t/R),\\
 |T^2-2\|x\|^2|=O(\sqrt t),\qquad \|TY-xx^t\|=O(\sqrt t),\\
                  |T(Y_{00}-1)|=O(\sqrt t).
 \end{gathered}                                                       \tag{2}
$$
The last line follows from the trace report. It makes the polynomial $Y_{00}$ identically one. Hence $T=t^2+O(\sqrt t)$, $R\asymp t^2$. The projection of $w$ onto $v$ has length $|T|R/2$, so $H\gg t^8$. It remains to exclude $t$ linear in the original parameter.

If $t$ were linear, we could use $t$ itself as parameter and all entries would still be real polynomials. By (2) the polynomial $2\operatorname{tr}Y-t^2$ is $O(\sqrt t)$ and hence a constant $\delta$. Thus
$$
                  T=t^2+\delta+O(t^{-3/2}).
$$
Let $p$ now denote the **entire** first column of $Y$, including its entry $1$. Since $\|x\|=O(t^2)$, the first column of the matrix estimate gives $p=O(t)$. Write $p=ct+d$ for constant vectors, with $d_0=1$. Then $x-tp=O(1)$ is constant. Using $tx-Tp=O(\sqrt t)$ once more identifies that constant as $\delta c$. Consequently
$$
       2\|ct^2+dt+\delta c\|^2=(t^2+\delta)^2+O(\sqrt t).
$$
Comparison at degree four gives $2\|c\|^2=1$. At degree two it gives $2\|d\|^2+2\delta=2\delta$, contradicting $d_0=1$. This proves the degree lower bound without using discreteness, even if feasibility and escape were tested just at large integer parameters.

## A nonnegative cubic with a unit gap

Take
$$
                 J_n=M^2G_n+(Y_{00}-1)^2+\|r\|^2 .
$$
The [sum of nonnegative terms](one-free-hard.md#the-cubic-identity) proves nonnegativity on the real epigraph. At integer values at most one, $G_n=0$. If $v=0$ then (3) of that identity forces $w=0$, $U=0$, $H=\|r\|^2$, and the value bound forces $r=0$. Otherwise the trace report and equality in the minors give $T=x_0^2\ne0$, $Y_{00}=1$, $Y=hh^t$ with $h_i=Y_{i0}$, and $W=(T/2)Y$. The reports therefore give an integer solution with first digit $n$. Conversely (8) produces zero on every positive input. This proves the assertion.

For a nonrecursive set there can be no total computable upper bound, as a function of the input, on the least coefficient height of a degree-sixteen integral escaping path on positive inputs. Otherwise enumerate all paths up to that bound and test their eventual feasibility and escape by leading coefficients after substitution. The same argument applies to integral polynomial right inverses of this degree by testing polynomial identities. The obstruction persists if one bounds the size of the values at seventeen prescribed distinct integers instead, by interpolation. $\square$
