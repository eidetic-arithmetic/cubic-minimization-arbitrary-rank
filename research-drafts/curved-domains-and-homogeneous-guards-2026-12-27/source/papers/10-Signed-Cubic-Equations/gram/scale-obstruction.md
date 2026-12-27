# When a negative real value fills the homogeneous levels

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [The rank-two paraboloid](two-guard.md#the-result) · [The nonnegative scale identity](rectangular.md#a-rectangular-table) · [Exact checks](check_scale_obstruction.py)

## The complete image in the sign-changing case

Let $k$ be a positive integer, $w=(w_1,\ldots,w_d)$ with $d\ge4$, and $r$ a list of four variables. Use the homogeneous forms
$$
\begin{aligned}
 Q&=yt-X^2-M^2,\\
 G&=t\|w\|^2-2w_1(XZ_1+MZ_2)+C(t,X,M,w,v)
                  +yH(y,t,X,M,w,v,Z_1,Z_2),\\
 F&=y^3+k\left(G+y\|r\|^2\right).
\end{aligned}                                                        \tag{1}
$$
Here $v$ is any additional list, $H$ is any integral quadratic form and $C$ is any integral cubic form satisfying
$$
          C(0,0,0,w,v)=0,\qquad C(t,X,M,w,0)=C_0(t,X,M).                \tag{2}
$$
The two displayed table entries $Z_1,Z_2$ are independent variables. The other columns of a full rectangular table fit in $v$. Indeed the terms $-2w_j(XZ_{1j}+MZ_{2j})$ for $j>1$ satisfy (2), and a column with starting slot $y$ contributes a multiple of $y$.

**Theorem.** Choose either $Q\ge0$ or $Q=0$. Suppose there is a real point of the chosen set with $y=1$ and $F<0$. Then the full set of integers $N$ represented by $F$ on the chosen set of integer points is as follows.

* For $Q\ge0$, require precisely that $N$ be a cube modulo $k$.
* For $Q=0$, require that same congruence. In addition, if $e=v_3(k)$ and $v_3(N)=3h<e$ with $h$ odd, require that $N$ be a cube modulo $3^{e+1}$.

Use $v_p(0)=\infty$. Every admitted level has solutions with arbitrarily large $|y|$. In particular **level one always occurs** under the real hypothesis. The sign condition is effectively testable by real quantifier elimination.

The proof will use one more power of $p$ at certain primes $p\equiv3\pmod4$. For $p\ne3$ the extra condition follows from ordinary unit lifting. At three it can matter. Take $k=81$, $C=0$, $H=-y^2$. The level $54$ is a cube modulo $81$ but not modulo $243$, since $54/27=2$ is not a cube modulo $9$. The point $y=6$, $t=214$, $w_1=1$ with every other variable zero gives $F=54$ with $Q>0$. At $y=1$ and all other variables zero one has $F=-80$ and $Q=0$, so both real hypotheses hold.

## The fixed part of the scale

Necessity of the cube congruence follows from (1). For the boundary consider any prime $p\equiv3\pmod4$ with $p^e\parallel k$ and $v_p(N)=3h<e$, $h$ odd. Then $v_p(y)=h$. The valuation of a nonzero sum of two squares at $p$ is even. Since $yt=X^2+M^2$, all of $X,M,t$ are divisible by $p$, including when the sum vanishes. By (2), $p\mid G$ and therefore $N\equiv y^3\pmod{p^{e+1}}$. For $p\ne3$, divide the original congruence by $p^{3h}$ and lift its unit cube root by one step using the nonzero derivative. This proves all the necessary conditions.

For the construction it suffices to represent $N'=\varepsilon N$ for either global sign $\varepsilon$, since negating every coordinate preserves the guard. We first choose a positive integer $a$ such that
$$
                   a^3\equiv N'\pmod k,\qquad
                   \lambda=(N'-a^3)/k .                             \tag{3}
$$
For the inequality choose any positive representative of a cube root with $\varepsilon=1$. For the boundary we also arrange
$$
          p\mid\lambda\quad\text{whenever }p\equiv3\pmod4
                                   \text{ and }v_p(a)\text{ is odd}. \tag{4}
$$

For every $p^e\parallel k$ with $v_p(N)<e$ choose $a_p$ of valuation $h_p=v_p(N)/3$ satisfying the cube congruence for $N$ modulo $p^e$, and modulo $p^{e+1}$ when $p\equiv3\pmod4$ and $h_p$ is odd. These choices exist by the hypotheses and the unit lifting above. For $v_p(N)\ge e$ take $h_p=2e$ and $a_p=p^{h_p}$. Write $b=\prod_{p\mid k}p^{h_p}$. Choose $\varepsilon$ so that the unit $\varepsilon a_2/b$ is $1$ modulo $4$ if $2\mid k$, taking either sign otherwise.

We may choose
$$
     a=b(u^2+v_0^2)>0,\qquad
     u^2+v_0^2\equiv \varepsilon a_p/b\pmod{p^{e+1}}
                                                \quad(p^e\parallel k).
$$
Indeed every unit at an odd prime is a sum of two squares modulo $p$, by intersecting the square residues with their translate reflected about the desired sum. At least one coordinate is nonzero and can be lifted. At two, subtracting either $0$ or $4$ from a unit equal to $1$ modulo $4$ leaves a unit equal to $1$ modulo $8$, a square to every required precision. Use the Chinese remainder theorem and take a nonzero pair. This also works for $k=1$ with empty prescriptions. The congruences give (3), and at primes of $k$ they give (4). Outside $k$ a prime $3$ modulo $4$ occurs in $a$ only to even order.

For the boundary choose integers $X_*,M_*$ such that
$$
     t_*=(X_*^2+M_*^2)/a\in\mathbf Z,\qquad
     \gcd(t_*,a)=\prod_{\substack{p\equiv3\bmod4\\ v_p(a)\ {\rm odd}}}p .
                                                                         \tag{5}
$$
For $p^h\parallel a$ choose a local pair modulo $p^{2h}$ whose sum of squares has valuation $h$ unless the prime occurs in the product, when we choose valuation $h+1$ before reduction. For even $h$ take $(p^{h/2},0)$. For odd $h$ at two take $(2^{(h-1)/2},2^{(h-1)/2})$. At a prime equal to $1$ modulo $4$ one can choose a square root of $-1$ modulo $p^h$ and a lift failing modulo $p^{h+1}$, paired with $1$. At the remaining odd $h$ take $(p^{(h+1)/2},0)$. These prescriptions give precisely the gcd in (5), including $h=1$, by the Chinese remainder theorem.

For the inequality use $X_*=M_*=0$, $t_*=1$. In both cases there is a choice $w_*$ modulo $a$ with
$$
       t_*\|w_*\|^2+C_0(t_*,X_*,M_*)\equiv\lambda\pmod a .              \tag{6}
$$
For the boundary the gcd in (5) divides all of $t_*,X_*,M_*$ and divides $\lambda$ by (4). Thus one can solve the linear congruence for $\|w_*\|^2$, then use four squares on a nonnegative representative. In the inequality case the coefficient is one.

## Approximating a real direction and correcting the remaining residue

In the real negative point set $r=0$, which preserves strict negativity. For the inequality we may also arrange $t>X^2+M^2$ there by a small perturbation. Write its coordinates other than $y=1,r=0$ with subscript $0$.

Let $s$ tend to positive infinity through multiples of $2ka^2$, and put
$$
                          q=s^2+1,\qquad y=aq .
$$
In particular $q$ is odd and prime to $a$. We approximate the chosen real coordinates after division by $y$. The first goal is
$$
 \begin{gathered}
 X\equiv X_*,\quad M\equiv M_*\pmod{a^2},\qquad
                  M\equiv s X\pmod q,\quad \gcd(X,q)=1,\\
                       X/y\to X_0,\qquad M/y\to M_0 .
 \end{gathered}                                                       \tag{7}
$$

We will twice use the elementary fact that any interval of $q^{o(1)}$ consecutive integers of a suitable computable length contains an integer prime to $q$. Indeed inclusion-exclusion in an interval of length $L$ gives at least $L\varphi(q)/q-2^{\omega(q)}$ such integers. Since $q/\varphi(q)\le2^{\omega(q)}$, length $2\cdot4^{\omega(q)}$ suffices and is $q^{o(1)}$ by $q\ge\omega(q)!$. An affine progression with step prime to $q$ obeys the same estimate.

Set $\alpha=(aX_0-X_*)/a^2$, $\beta=(aM_0-M_*)/a^2$, $i=\lfloor s\alpha\rfloor$, $j=\lfloor s\beta\rfloor$. Choose $b_0=q^{o(1)}$ in absolute value so that $x=s i+j+b_0$ is prime to $q$. Use
$$
       m=-i+s(j+b_0),\qquad
       X=q X_*+a^2 x,\qquad M=q M_*+a^2 m .
$$
Then $m-sx=-iq$, $x/q\to\alpha$ and $m/q\to\beta$. This gives (7).

On the boundary take $t=(X^2+M^2)/y$. This is integral by (5) and (7) since $s^2\equiv-1\pmod q$. Also $t\equiv t_*\pmod a$ by (7) and $q\equiv1\pmod{a^2}$. By construction $t/y\to t_0$. For the inequality simply choose $t\equiv t_*\pmod a$ nearest $yt_0$. The strict real inequality holds for all large $s$.

Approximate the remaining coordinates by rounding their $y$-multiples in the classes
$$
                    w\equiv w_*,\qquad Z_1,Z_2,v\equiv0\pmod a .
$$
For $w_1$ also require coprimality to $q$. The short interval argument makes the change $o(y)$. By (2) and (6) this gives
$$
                   G\equiv (N'-y^3)/k\pmod a
$$
since $q\equiv1\pmod k$. It remains to impose the same congruence modulo $q$.

Change $Z_1,Z_2$ by $a\Delta_1,a\Delta_2$. Modulo $q$ the change to $G$ is exactly
$$
                       -2a w_1 X(\Delta_1+s\Delta_2).
$$
The coefficient is a unit. Every residue has a representative $\Delta_1+s\Delta_2$ with $0\le\Delta_i\le s$, by division by $s$ on the interval $[0,s^2]$. These changes are $o(y)$ as well. Thus
$$
        F(y,t,X,M,w,v,Z_1,Z_2,0)\equiv N'\pmod{ky}.
$$
After division by $y^3$ the left side tends to the strictly negative real value. Consequently $(N'-F)/ (ky)$ is a positive integer for all sufficiently large $s$. The four remaining squares represent it exactly. This completes the proof.

## Why the two-square objective cannot be homogenized this way

Take [the cubic (11)](two-guard.md#realizing-the-test-by-one-cubic), denote its homogenization in $y$ by $J_n^h$ and try $y^3+k_0J_n^h$ for any positive integer $k_0$.

On the real boundary $y=1$ the affine objective tends to minus infinity for every $n$ for the following choice of the source. Take a representation (3) there with the source polynomial replaced by $P^2+T_{d+1}^2$ in one more digit, which preserves its signed zero test. Set $u_{\mathbf e_1}=n$ and assign arbitrary fixed real values to the remaining moments, using $u_{2\mathbf e_{d+1}}$ to force $[P^2+T_{d+1}^2]=0$. The moments need not be consistent powers. Use (4) of that construction for $M$ and solve each equation (5) over the reals for its quotient. The quotients are still $O(\xi^{2(d-1)D})$ with $d,D$ for the enlarged list. Indeed after division by $\xi^{2(i-1)k}$ one may bound the expanded expression using $M-\xi^{2J}=O(\xi^{2(d-1)})$ and fixed moments. Thus (7) there is $o(M)$. All table reports can be met exactly over the reals. This supplies the required real sign on $Q=0$.

Here $k=k_0$ and the first two terms of $G$ in (1) have the additional factor $128^2$. To attain **level one** take $a=1$ and $s$ a multiple of $2k$, so the additional factor is a unit modulo $q$ and the fixed congruence modulo $a$ is empty. All other steps are unchanged. In particular level one has integer points on the boundary for every input. More generally the same level-one argument permits any positive integer factor on the two table terms by taking $s$ divisible by it.

Even without the extra dummy digit, a computable reduction in this format with strictly negative normalized real witnesses on every positive input cannot encode a nonrecursive set at level one. Soundness would make the real sign test equivalent to membership, and that test is decidable.
