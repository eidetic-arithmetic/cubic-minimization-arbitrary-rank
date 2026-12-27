# A prime grid with exactly one visit between two large heights

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The fixed triangle](../general/triangle.md#1-what-persists-at-rank-six) · [Integer certificate](check_big_visit.py)

**Theorem.** Set $m=2114842146729267139$. On the nonnegative grid $m^{-1}\mathbb Z^6$ there is exactly one point of the fixed $2,3$ triangle satisfying
$$
       2^{275}\le T\le2^{293},\qquad f\le1/4.
$$
Its height is below $2^{276}$ and its objective is strictly between $-1/60$ and $-1/64$. The denominator is prime and the seven integers consisting of the denominator and the six numerators are pairwise coprime. This proves a finite interval statement, leaving later heights open.

## The point

The tuple named `POINT` in [the certificate](check_big_visit.py) gives its six numerators, in order $(h,x,z,y,v,w)$, so $T=h/m$. The integer returned by `value` is $36m^3 f$. Direct comparisons prove the height and value inequalities. The prime certificate gives a base of order $m-1$ modulo $m$, with the factors of $m-1$ certified recursively down to trial division. The same script verifies [both cubic reconstructions](residue.md#2-the-fixed-example) after multiplying the rational entries by $6m$. It tests the nonzero moduli, discriminant equations, reconstruction quotients and mixed residual on the given point. Run `python3 -B check_big_visit.py` with standard Python.

To find the point we reduced an integer approximation to the [full lattice of the varying grid](grid.md#2-why-just-one-projection-suffices), at $M=2^{60}$, $L=2^{276}$, $B=1$. Specifically take $S=2^{416}$, approximate the last five direction coordinates by $q_i/S$ by flooring, and the negative offsets by $c_i/S$ with $c_i$ nearest to $j_i q_i/6$ for $j=(5,4,1,2,3)$. Reduce the lattice of
$$
      (L m,h,(S y_i-q_i h+c_i m)_{i=1}^5)
$$
for integral inputs, writing $y_i$ here for the last five numerators. Try combinations with coefficients from $-2$ to $2$ on a reduced basis. This search and the choice of reduced basis are unnecessary to verify the certificate.

## A width bound with constants

Write $p=(1,a,a^2,b,b^2,ab)$, $a^3=2,b^3=3$ positive, and $u_i/p_i=(0,-5,-4,-1,-2,-3)_i/6$. For any point $X$ of the sublevel in the stated range,
$$
                    |X_i-Tp_i-u_i|\le2 T^{-1/2}.                \tag{1}
$$
Indeed the three edge norms in $f$ are nonnegative and sum to at most $3T/4+1/4\le T$. In the normalized coordinates each norm is half the sum of the three inputs times the sum of their three squared pair differences. The two triples containing $T-1$ or $T$ therefore have all differences at most two. In particular both other vertices are at least $T-3$. The third edge now has all differences at most two as well.

Write $X_i=Tp_i+u_i+p_i Y_i$, so $Y_0=0$ and $\|Y\|_\infty\le7$. The [stationary expansion](last-visit.md#the-actual-cubic-objective) gives
$$
                  f(X)=TQ(Y)+f(u+pY),
$$
with coordinatewise product and $Q$ equal to $3/2$ times the sum of squared pair differences of $Y$ on the three edge triples. Every coordinate is at graph distance at most two from the first, so $Q(Y)\ge(3/4)\|Y\|_\infty^2$. Each normalized input in the constant term has size at most ten, giving $|f(u+pY)|\le18000$. This first gives $\|Y\|_\infty<2^{-40}$. Since $f(u)=-3/8$ and each of the nine individual partial derivatives of the edge norms on the normalized box of radius two has size at most 24, it follows that $TQ(Y)<2/3$. Thus $\|Y\|_\infty\le\sqrt{8/9}\,T^{-1/2}$. The largest $p_i$ is $b^2<2.1$, proving (1).

## Six independent tests exclude a second point

For two such points let $v$ be their difference multiplied by $m$. Then $v$ is integral, $|v_0|<2^{354}$ and
$$
           |v_i-p_i v_0|\le4m\,2^{-275/2}<2^{-74} \qquad (i>0).
$$
The six rows named `ROWS` in the certificate form a determinant of absolute value one. Each satisfies
$$
           \sum_{i>0}|r_i|<2^{73},\qquad |r\cdot p|<2^{-356}.
$$
For the second inequality the verifier floors $2^{429}p_i$ by integer cube roots and adds the full coefficient sum as rounding allowance. Thus $|r\cdot v|<1/4+1/2<1$ on each row. All six integer readings vanish, proving $v=0$. This step uses homogeneous differences between visits and does not exclude an isolated later visit.
