# A small integer product on the rank-one branch

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Square determinants](fixed-determinants.md#1-the-square-determinants-cannot-vanish-late) · [The level and transverse ellipsoid](last-visit.md#the-actual-cubic-objective)

Use the actual integer entries $n,X,Z,Y,V,W$, in that order on the ray $(1,a,a^2,b,b^2,ab)$ with $a^3=2,b^3=3$. Thus these are the entries **before** multiplying by six in [the edge reduction](residue.md#2-the-fixed-example). Put
$$
             J=XY-(n-1/2)W,\qquad U=X^2-(n-1)Z.
$$

## Keep the mixed edge

**Theorem.** At any sufficiently high integer point of the nonnegative orthant with $f\le 1/4$, the equation
$$
                           XZ=(n-1)(2n-1)                              \tag{1}
$$
forces either $J=0$ or $2UJ=X$. More precisely put
$$
       n-1=uQ,\quad X=uP,\quad Z=vQ,\quad 2n-1=vP,
          \qquad Pv-2Qu=1,\qquad u,v,P,Q>0 .                         \tag{2}
$$
Then there are integers
$$
                C=uP^2-vQ^2,\qquad j=2uY-vW
$$
with $C\ne0$, and only the following cases can occur.
* If $j=0$ then $Y=vR$, $W=2uR$ for a positive integer $R$.
* Otherwise $C=j=1$ or $C=j=-1$. Then $u,v,P,Q\asymp\sqrt n$, and $Y=vR-jQ$, $W=2uR-jP$ for an integer $R$.

The initial height bound is effective. If $f\le-1/18$ then only the first case can occur. At $f=1/4$ the opposite equation $YV=3n(n-1/2)$ is impossible, regardless of (1).

**Proof.** Reduce $X/(n-1)=P/Q$ to get (2) by (1). The square determinant theorem applied after clearing the grid gives $U=uC\ne0$. Since $2J=Pj$, the quotient
$$
                         \frac{2UJ}{X}=Cj                              \tag{3}
$$
is integral. This is a divisibility at the point, using (1).

By the [actual sublevel expansion](last-visit.md#the-actual-cubic-objective), write
$$
 (X/a,Z/a^2,Y/b,V/b^2,W/(ab))
   = n\mathbf1-(5,4,1,2,3)/6+n^{-1/2}(r,s,d,e,w).
$$
All five errors are bounded. Moreover
$$
 q=3(r^2+s^2-rs+d^2+e^2-de+s^2+w^2+e^2-sw-se-we)
                  =f+3/8+O(n^{-1/2}).
$$
Equation (1) gives $r+s=O(n^{-1/2})$. Thus for the purpose of evaluating $q$ and the leading products we can set $s=-r$ with error $O(n^{-1/2})$. We obtain
$$
 U=3a^2 r\sqrt n+O(1),\qquad
 J=ab(r+d-w)\sqrt n+O(1),\qquad
 Cj=6a^2 b\,r(r+d-w)+O(n^{-1/2}).
$$
On $s=-r$ the sharp interval for $r(r+d-w)/q$ is $[-2/27,2/9]$. For instance, for the matrices $E,Q_0$ of $r(r+d-w)$ and $q$ in $(r,d,e,w)$ the characteristic polynomial of $Q_0^{-1}E$ is $x^2(x+2/27)(x-2/9)$. Consequently
$$
       -\frac{5a^2b}{18}+O(n^{-1/2})\ \le\ Cj\ \le                              \frac{5a^2b}{6}+O(n^{-1/2}).
$$
As $(a^2b)^3=12$, this interval lies strictly between $-1$ and $2$ for large $n$. With $f\le-1/18$ its upper endpoint improves to $23a^2b/54+O(n^{-1/2})<1$. The strict margins and all initial comparisons can be effected by real elimination.

Thus (3) is zero or one as asserted. In the latter case $|U|=u$ and $2|J|=P$, both $O(\sqrt n)$ with $uP=X\asymp n$, which gives the four size assertions. Since $\gcd(2u,v)=1$ and $2u(Y+jQ)=v(W+jP)$ by (2), the parametrizations follow.

Finally
$$
 \begin{aligned}
 36f={}&36((n-1)^3+n^3)+18(X^3+Z^3)+12Y^3+8V^3+6W^3\\
       &-54(n-1)XZ-36nYV-18ZVW-27n .
 \end{aligned}
$$
At $f=1/4$ the right side is odd, so $n$ is odd. Then $3n(n-1/2)$ is not integral. $\square$

This uses the shared height and all three edges in the ellipsoid. It does not bound $n$ on the remaining two branches or when (1) fails. The [checks](check_fixed_mixed.py) expand the arithmetic identities, compute the generalized eigenvalues and verify the strict margins.
