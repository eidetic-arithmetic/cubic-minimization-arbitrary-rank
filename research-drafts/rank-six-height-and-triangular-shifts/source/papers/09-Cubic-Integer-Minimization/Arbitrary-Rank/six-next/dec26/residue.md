# Two cubic norm equations at the square root of the height

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The fixed shifted triangle](../general/triangle.md#1-what-persists-at-rank-six)

## 1. One edge

Let $A$ be a positive integer which is not a cube, $a=\sqrt[3]A$, and let $c,d$ be distinct integers. For integer $h\to+\infty$ seek integers $y,z$ with
$$
      y=a(h+c)+O(h^{-1/2}),\qquad z=a^2(h+d)+O(h^{-1/2}).             \tag{1}
$$
Put $L=h+2c-d$, $e=3(d-c)$, $G=A(L+e)$. Define
$$
 U=y^2-Lz,\quad V=z^2-Gy,\quad W=yz-LG,\qquad D=W^2-UV,
$$
$$
 C=N_{\mathbb Q(a)/\mathbb Q}(V+a^2U-aW)
   =A^2 U^3+V^3+A(3UVW-W^3),\qquad
 F=2A^2U^3+A(3UVW-W^3).
$$

**Theorem 1.** Up to an effectively bounded initial range, (1) is equivalent, with effective changes in the implied constants, to finding integers $U,V,W,b$ with
$$
 \begin{gathered}
        CD\ne0,\qquad b^2=4C+A^2e^2(W^2-4UV),                      \tag{2}\\
        2C\mid bD-eF,\qquad h=\frac{bD-eF}{2C}-2c+d,                \tag{3}\\
        |U|,|V|,|W|,|b|,|C|\ll \sqrt h.
 \end{gathered}
$$
Recover the original pair by
$$
       y=\frac{LWV+GU^2}{D},\qquad z=\frac{GWU+LV^2}{D}.           \tag{4}
$$
Both quotients are automatically integral. Thus all variable prime powers needed to get an integral triple are accounted for by the single divisibility in (3). In the other direction the sign of $b$ is fixed by (3).

**Proof.** The two identities $Wy-Uz=LV$, $Wz-Vy=GU$ give the displayed inverse when $D\ne0$. Direct expansion gives
$$
 D^2=G^2 U^3+L^2 V^3+GL(3UVW-W^3),
$$
so $L$ satisfies
$$
     C L^2+e F L+A^2e^2 U^3-D^2=0.                                \tag{5}
$$
The discriminant factors as
$$
      D^2\big[4C+A^2e^2(W^2-4UV)\big],
$$
because $(W^3-3UVW)^2-4U^3V^3=D^2(W^2-4UV)$. Hence $(2CL+eF)/D$ is rational with integral square, giving (2) and (3).

For the size bounds write $r=h+c$, $s=h+d$, $y=a(r+\delta)$, $z=a^2(s+\epsilon)$. All three quadratics are $O(\sqrt h)$ by expansion. More precisely,
$$
 V+a^2U-aW
   =a^4\big[3(r-s)(\delta-\epsilon)+\delta^2+\epsilon^2-\delta\epsilon\big].
$$
The identity follows by dividing $U,V,W$ respectively by $a^2,a^4,a^3$ before expanding. Thus one factor of $C$ is $O(1/\sqrt h)$ and the other two are $O(\sqrt h)$, giving the bounds for $C$ and then $b$.

Here are the exceptions. $C=0$ forces $U=V=W=0$ by independence. If $D=0$, the quadratic part of $D/a^6$ in $(h\delta,h\epsilon)$ at top order is
$3h^2(\delta^2-\delta\epsilon+\epsilon^2)$. All other terms are $O(1+h(|\delta|+|\epsilon|))$ on (1), as the errors are bounded there. It follows that both errors are $O(1/h)$ and all three quadratics are bounded. For each bounded tuple with $C\ne0$, (5) bounds $L$. At the zero tuple $y^3=L^2G$ for large $h$, since $LG\ne0$ there. Outside the primes dividing $Ae$, the positive integers $L,L+e$ have valuations divisible by three, since their gcd divides $e$. Consequently $L=l u^3$, $L+e=m v^3$ with positive cube-free $l,m$ supported on that fixed prime list. The finitely many equations $m v^3-lu^3=e$ are effective by the classical Thue theorem with Baker's bounds when $m/l$ is not a cube. In the other case $m=l$ and difference of cubes suffices. The assumption $e\ne0$ is used here.

Conversely (2) and (3) give (5). Write $Y=LWV+GU^2$, $Z=GWU+LV^2$ and $E=CL^2+eFL+A^2 e^2U^3-D^2$. Direct multiplication gives
$$
   Y^2-LDZ-UD^2=UE,\qquad Z^2-GDY-VD^2=VE,\qquad YZ-(LG+W)D^2=WE .
$$
Thus (4) solves the three quadratic equations. The rational $y$ solves the monic equation
$$
       (y^2-U)^2=L^2(V+Gy),
$$
and is integral. The equation $(z^2-V)^2=G^2(U+Lz)$ does the same for $z$. No coprimality condition on the residuals was used.

Finally $y/h,z/h$ are bounded by their scaled monic equations, and $yz=LG+W\asymp h^2$ gives matching lower bounds in modulus. In fact $y^2=Lz+U$ and $z^2=Gy+V$ give positivity for large $h$. Multiplying these respective equations by $y,z$ gives
$$
          y^3=L^2G+O(h^{3/2}),\qquad z^3=LG^2+O(h^{3/2}).
$$
Since $L^2(L+e)=(h+c)^3+O(h)$ and $L(L+e)^2=(h+d)^3+O(h)$, this yields (1). All archimedean comparisons are polynomial inequalities with fixed algebraic coefficients and can also be made effective by real elimination. $\square$

## 2. The fixed example

Multiply the six integer entries in [the example at contact $-3/8$](../general/triangle.md#1-what-persists-at-rank-six) by six. Write the resulting entries as $h,x,z,y,v,w$. Use Theorem 1 twice, with
$$
\begin{array}{c|r|rr|r|r}
 \text{pair}&A&c&d&L&e\\\hline
 (x,z)&2&-5&-4& h-6&3\\
 (y,v)&3&-1&-2& h&-3
\end{array}
$$
Keep **the same integer** $h$ in (3) for both equations. For the last entry use one further integer $J$, with
$$
        |J|\ll \sqrt h,\qquad (h-3)\mid xy-J,\qquad w=\frac{xy-J}{h-3}.
$$
Indeed $x y=\sqrt[3]6\,(h-5)(h-1)+O(\sqrt h)$ and $(h-5)(h-1)-(h-3)^2=-4$. Thus this condition is equivalent up to constants to the final shifted approximation. Retain the grid $6\mid h,x,z,y,v,w$ and test the original width and level on division by six. This is an exact reduction outside a computable initial box, also at level $1/4$. Other fixed rational grids are handled by a common denominator in place of six and the corresponding rescaled shifts.

The new moduli $2C$ have size only $O(\sqrt h)$ even though the three reconstruction numerators in (3) and (4) can have order $h^{3/2}$ or larger. The proof preserves the full moduli even when their prime supports intersect. It does not bound the common $h$. The outstanding issue is to exclude arbitrarily large simultaneous values of the two rational functions (3) on the two integral cubic hypersurfaces (2), with the last congruence and the prescribed grid.
