# Every quadratic completion of the triangle has large denominator

Jason Gray and Nick Etz · 27 December 2026 · Research draft with mathematical and writing assistance from OpenAI Codex

[Single quotient and logarithmic estimate](quotient-phase.md) · [The ten minor readings](../dec26/small-minor-jets.md#a-proper-subset-valid-for-all-small-values-together) · [Symbolic checks](check_quotient_pencil.py)

## A simultaneous bound

Write $a=\sqrt[3]2$, $b=\sqrt[3]3$, $\gamma=ab$. On the original nonnegative integer triangle with $f\le1/4$ and $n\ge1$ use the ten readings $R$ in the linked list. For any integers $q\ne0$, $s_R$, $k_0$, put
$$
 N=12\left(q ZV+\sum_R s_R R+k_0\right),\qquad
 D=\frac{2n-1}{\gcd(2n-1,N)}.
$$
Here $N$ is integral even for the readings with a half-integral shift.

**Theorem 1.** There is an absolute effective constant $C$ such that
$$
           n\le \left(2D(1+|q|+\max_R|s_R|+|k_0|)\right)^C .       \tag{1}
$$

This tests every short integer combination of the ten quadratic errors at once, with an arbitrary small integer remainder. For instance $q ZV+s_S S$ ranges through all $r ZV+s W^2$ with $r+s\ne0$. The common divisor in (1) can use any prime powers of $2n-1$ in any combination.

Here is the general statement. Suppose $h,B,M\ge1$ and
$$
 (x,z,y,v,w)=h\mathbf1+(-2,-1,2,1,0)+h^{-1/2}(r,i,d,j,W_0),
 \qquad \|(r,i,d,j,W_0)\|_\infty\le B .
$$
Use rational entries $h,\mathcal X=ax,\mathcal Z=a^2 z,\mathcal Y=by,\mathcal V=b^2v,\mathcal W=\gamma w$ with individual denominators at most $M$. Use the scaled readings
$$
\begin{array}{ll}
 A=\mathcal X\mathcal Z-2h(h-3),& B'=\mathcal Y\mathcal V-3h(h+3),\\
 U=\mathcal X^2-(h-3)\mathcal Z,& D'=\mathcal Y^2-(h+3)\mathcal V,\\
 P=\mathcal Z^2-2h\mathcal X,& Q=\mathcal V^2-3h\mathcal Y,\\
 K=\mathcal Z\mathcal W-2(h-3)\mathcal Y,&
 L'=\mathcal V\mathcal W-3(h+3)\mathcal X,\\
 J=\mathcal X\mathcal Y-h\mathcal W,& S=\mathcal W^2-\mathcal Z\mathcal V .
\end{array}                                                        \tag{2}
$$

**Theorem 2.** Let all $d_R,d_0$ be rational of multiplicative height at most $M$. If
$$
              \gamma^2g=\frac{\mathcal Z\mathcal V+\sum_R d_R R+d_0}{h}
                                                                       \tag{3}
$$
also has denominator at most $M$, then $h\le(2BM)^C$ for an absolute effective $C$.

In fact (3) uses the entire space of rational quadratic numerators whose value on the central affine line is $\gamma^2 h^2+O(1)$. To check this, sort the degree-two monomials by the exponents of $a,b$ modulo three, which give nine independent classes. In each of the six classes of the entries the leading coefficient has to cancel and the linear correction is then unique. These give nine differences in total. The two classes of $a^2 b,ab^2$ have two monomials each with distinct sums of shifts, so both coefficients must vanish in each. In the class of $\gamma^2$ there are just the two products in $S$, with zero shift sums. This leaves the ten differences in (2) and one free constant.

For (1) set $h=6n-3$ and $(\mathcal X,\mathcal Z,\mathcal Y,\mathcal V,\mathcal W)=6(X,Z,Y,V,W)$. Now (2) gives 36 times the original readings. Use $d_R=s_R/q$ and $d_0=36k_0/q$. The denominator in (3) is at most $D|q|$. Apply the [explicit width](../dec26/fixed-height.md#an-explicit-width) and absorb fixed factors.

## Five equations with the last coordinate free

Write $G=\sqrt h(g-h)$. In this proof $E=(2BM)^{O(1)}$ with an absolute effective exponent allowed to increase. Write $\simeq$ for an error at most $E h^{-1/2}$. Take $h$ above any needed fixed power of $2BM$. From (2) and (3) we have $|G|\le E$. Introduce
$$
\begin{aligned}
 A_1&=r+i,&B_1&=d+j,&C_1&=r-2i,&D_1&=d-2j,\\
 u&=A_1+B_1,& k&=C_1+D_1,&Y&=A_1-B_1,&Z&=C_1-D_1,\\
 T&=W_0-G/2,&\delta&=G-(u-k)/3,& m&=u+k+\delta,&
 J_1&=(2u+k)/3-W_0 .
\end{aligned}
$$
In particular $J_1=r+d-W_0$. The coefficient of $\sqrt h$ in each reading of (2) is the corresponding entry in the table
$$
\begin{array}{ll}
 \ell_A=a^3 A_1,& \ell_{B'}=b^3 B_1,\\
 \ell_U=a^2(2r-i),&\ell_{D'}=b^2(2d-j),\\
 \ell_P=a^4(2i-r),&\ell_Q=b^4(2j-d),\\
 \ell_K=a^3 b(i+W_0-d),&\ell_{L'}=b^3a(j+W_0-r),\\
 \ell_J=\gamma J_1,&\ell_S=\gamma^2(2T+\delta).
\end{array}
$$
Consequently
$$
                       \gamma^2\delta\simeq\sum_R d_R\ell_R.       \tag{4}
$$

Use $q_0,F,\lambda,R_0$ given respectively by $q_0,F,\lambda,R$ of [the five readings](quotient-phase.md#five-bounded-readings), equations (4) there. Define $c,e$ by the **polynomial right sides of (5) there**. The factorized definitions are specific to $hg=zv$. Expanding with $g=h+G/\sqrt h$ free gives
$$
\begin{aligned}
 c&\simeq (u^2-Y^2)/4+\delta J_1,\\
 e&\simeq (k^2-Z^2)/4-\delta^2,\\
 q_0&\simeq 3T^2+9G^2/4,\\
 \lambda&\simeq u^2+uk+k^2+3k\delta-6\delta^2,\\
 6R_0&\simeq Y(10u-k-12G-12W_0)-Z(u+2k).
\end{aligned}                                                        \tag{5}
$$
These expansions, including cancellation in the quartic for $R_0$, are checked in [the script](check_quotient_pencil.py). Thus $c,q_0,L=\lambda-3e,R_0$ are rational and $e\in\gamma^{-1}\mathbb Q$, all of logarithmic height $O(\log(2BM))$. Indeed the polynomial terms have the indicated radical classes and bounded denominators by (3), and (5) bounds the absolute values. Also $q_0=N(h,w,g)>0$ by the norm formula and $w\ne h$.

**Separation of the parameter.** For every fixed $\eta>0$, and any nonzero polynomial $D_*(X)$ of bounded degree with coefficients in $\mathbb Q(a,b)$ of logarithmic height $O(\log(2BM))$, we may assume
$$
                          |D_*(G)|\ge h^{-\eta}.                    \tag{6}
$$
The threshold is a fixed effective power of $2BM$, uniform once the degree and height bounds and $\eta$ are fixed. Indeed a violation approximates $G$ algebraically to within $E h^{-\eta/\deg D_*}$ by factoring, with the constant case immediate. The $q_0$ equation approximates $T$ to within $E h^{-\epsilon}$ for some fixed $\epsilon>0$. Use the [unit and logarithmic estimate](quotient-phase.md#the-logarithmic-estimate) there for $\beta=(h+w+g)/3$. Its small conjugate satisfies exactly
$$
                 3\sqrt h\,\beta_1=\omega^2(T+G/2)+\omega G ,
                 \qquad \omega=\exp(2\pi\mathrm i/3).
$$
The modulus on the right is at least $E^{-1}$ by the norm $q_0/27$. The same proof with $\epsilon$ in place of $1/128$ gives $h\le (2BM)^{O(1)}$, as claimed.

## The generic equations

Regard $G$ as an indeterminate over $\mathbb Q(a,b)$ and replace $\simeq$ in (4) and (5) by equality. Work over the algebraic closure of $\mathbb Q(a,b)(G)$ with unknowns $u,k,T,Y,Z$. All the other letters in (4) and (5) are linear forms in these and $G$, or the fixed coefficients just described.

**Lemma 3.** Either the six equations have no solution, or there is a single sign $\sigma\in\{1,-1\}$ such that every solution satisfies
$$
               \delta=0,\qquad T=m/2,\qquad Y=\sigma u,\qquad
               Z=\sigma k,\qquad 3R_0=-\sigma q_0 .                \tag{7}
$$
In the latter case the five equations (5) have invertible Jacobian at every solution.

### Directions at infinity

Take a place of any solution above $G=\infty$ and write limits in the corresponding algebraic function field. The equations give
$$
\begin{aligned}
 T/G&\longrightarrow t,\qquad t^2=-3/4,\\
 m^2&=4\lambda/3-3G^2+12G\delta,\\
 u&=(m+3G-4\delta)/2,\qquad k=(m-3G+2\delta)/2,\\
 Y^2&=(m+3G)^2/4-(6G+4T)\delta-4c,\\
 Z^2&=k^2-4\delta^2-4e .
\end{aligned}                                                        \tag{8}
$$
The ratio $\delta/G$ has a finite limit. Otherwise $m^2/(G\delta)\to12$, $Y^2/(G\delta)\to-3-4t$ and $Z^2/\delta^2\to-3$. The squares of the two terms on the last line of (5), divided by $G\delta^3$, would have to agree in the limit. They give $441(-3-4t)$ and $-81$, which differ.

Write $z_*=\lim\delta/T$ and $p=\lim m/G$. To compute the directions set
$$
 u_*=(p+3-4z_*t)/2,\quad k_*=(p-3+2z_*t)/2,\quad W_*=t+1/2 .
$$
At $G=1$ in the homogeneous parts let
$$
\begin{aligned}
 Y_*^2&=u_*^2+4z_*t((2u_*+k_*)/3-W_*),\qquad
 Z_*^2=k_*^2-4z_*^2t^2,\\
 H_*&=(10u_*-k_*-12-12W_*)^2Y_*^2-(u_*+2k_*)^2Z_*^2 .
\end{aligned}
$$
Then $H_*=0$ and $p^2+3-12z_*t=0$. Eliminating $p$ gives the resultant, reduced using $t^2=-3/4$,
$$
       -\frac{2187}8 z_*(z_*+2)\big(t f_1(z_*)-f_2(z_*)\big),
$$
where
$$
\begin{aligned}
 f_1(z)&=6762z^4+14872z^3+7584z^2+1872z+192,\\
 f_2(z)&=1221z^4+8868z^3+10056z^2+2424z+864 .
\end{aligned}
$$
The polynomial $(3f_1^2+4f_2^2)/48$ is integral of degree eight and irreducible modulo 11. These calculations and the sign checks below are reproducible in [the script](check_quotient_pencil.py).

The field of this direction, generated by $t,z_*,p,Y_*,Z_*$, therefore has degree a power of two over $\mathbb Q$. Indeed $z_*$ is rational or has degree eight, and the remaining generators use only square roots. The nine classes $a^i b^j$ for $0\le i,j<3$ remain independent over this field by coprime degrees. Taking the $\gamma^2$ component in (4) at the direction now gives
$$
                        z_*=d_S(2+z_*).
$$
Thus $z_*$ must be rational, $z_*=-2$ is impossible and $z_*=0$, $d_S=0$ follow.

Now $p^2=-3$, $Y_*=\pm u_*$, $Z_*=\pm k_*$. Substituting the eight choices of signs for $2t/p,Y_*/u_*,Z_*/k_*$ in the unsquared equation gives precisely
$$
          t=p/2,\quad Y_*=\sigma u_*,\quad Z_*=\sigma k_*.
$$

### The first correction in the two directions

Interchange the edges if needed to take $\sigma=1$. This swaps $a,b$ and the corresponding rational cube factors, and changes the signs of $Y,Z,R_0$. At this direction
$$
       r_*=W_*=(1+p)/2,\qquad i_*=1,\qquad d_*=j_*=0,
$$
where stars again denote limits after division by $G$. The only nonzero entries of the table besides $\ell_S$ at the direction are $\ell_A,\ell_U,\ell_P,\ell_K$ in four distinct classes. Hence
$$
                   d_A=d_U=d_P=d_K=d_S=0.                         \tag{9}
$$

Divide the five unknowns by $G$ and put $s=G^{-2}$. The five equations (5) now have $G=1$ in their quadratic expressions and constants multiplied by $s$. In order $u,k,T,Y,Z$ the Jacobian of the five expressions for $c,e,q_0,L,R_0$ at $s=0$ has determinant $-243(1+p)/8$. Thus the solution has a unique formal expansion in $s$ at this direction by the implicit function theorem. The same determinant shows that the Jacobian over the function field is invertible.

Denote coefficients of $s$ in the normalized variables by a dot. Solving the linear system for the first correction gives
$$
 \dot\delta=\delta_{\rm rat}-\frac{9+5p}{54}e,\qquad
 \dot J_1=J_{\rm rat}-\frac{3+2p}{27}e,\qquad
       \dot B_1=c/u_*,\qquad \dot D_1=e/k_* ,                     \tag{10}
$$
where the two quantities with subscript $\mathrm{rat}$ belong to $\mathbb Q(p)$. Only the $e$ column of the inverse Jacobian is needed, as the other four inputs are rational. The last two identities follow immediately from the first two rows of (5), since $J_{1*}=0$.

Write $e=e_0/\gamma$ with $e_0\in\mathbb Q$. With (9) imposed, the surviving terms on the right of (4) use
$$
         b^3 B_1,\quad b^2(B_1+D_1),\quad -b^4D_1,\quad
                      b^3a(B_1-J_1),\quad \gamma J_1 .
$$
In the first correction the class of $1$ gives
$$
                  b^3 d_{B'} c/u_* -d_J(3+2p)e_0/27=0.
$$
Since $1/u_*=(3-p)/6$ and $3+2p$ are independent over $\mathbb Q$, we have $d_J e_0=0$. If $e_0\ne0$ this would force $d_J=0$. The class of $\gamma$ on the left in (10) would then have a nonzero coefficient from $\gamma^2\dot\delta$ with no matching term on the right of (4). Thus $e=0$.

All coefficients in the unique formal expansion now belong to $\mathbb Q(p)$. Comparing the class of $\gamma^2$ in (4) to **every order** gives $\delta=0$ identically. Equality in the expansion is equality in the function field.

### Determining the signs

We have $Z=\sigma k$ since $e=0$. If $\lambda\ne q_0$, the function $T^2=q_0/3-3G^2/4$ has a simple zero in the field of $G,m$ over algebraically closed constants. Indeed $q_0>0$ and $m^2=4\lambda/3-3G^2$ is nonzero at the roots. This includes the split case $\lambda=0$. Extend the sign change on $T$ fixing $G,m$ to the field including $Y$. It takes $Y$ to $\pm Y$. Subtracting the new last equation of (5) from the old one forces either $YT=0$ or $Y(4u+5k)=0$, both impossible at the indicated direction.

Thus $\lambda=q_0$ and $T=m/2$. We have the nonsingular conic $u^2+uk+k^2=q_0$. The last equation becomes
$$
                 (Y-\sigma u)(-2u-k)=6R_0+2\sigma q_0=:D_0 .
$$
Squaring $Y=\sigma u+D_0/(-2u-k)$ and using $Y^2=u^2-4c$ gives
$$
              -4c(-2u-k)^2=2\sigma u D_0(-2u-k)+D_0^2 .
$$
This identity on the conic evaluated at $k=-2u$ forces $D_0=0$. Consequently $Y=\sigma u$, and $q_0>0$ fixes the sign uniquely. This proves Lemma 3. $\square$

## Returning to the actual point

Over the function field there are at most two solutions by (7) and (8). In particular if there is a solution, the ideal generated by the six equations is radical. Indeed it has dimension zero and the invertible Jacobian makes each local ring a field, by Nakayama's lemma applied to its maximal ideal. Thus either $1$ belongs to the ideal or the two linear forms $Y-\sigma u,Z-\sigma k$ do. This membership holds over $\mathbb Q(a,b)(G)$ by scalar extension or linear algebra.

After clearing denominators each identity has a nonzero multiplier $D_*(G)$ on its left and polynomial coefficients on the right, all of bounded degree and logarithmic height $O(\log(2BM))$. For effectivity one can run polynomial ideal membership with representations, over the rational function field in $G$. The numbers of initial generators, degrees and variables are fixed. A uniform finite bound follows by branching on the leading monomials and zero tests in Buchberger's algorithm. Each reduction of a polynomial strictly decreases the term being reduced, and each new nonzero remainder strictly enlarges the leading monomial ideal. With a fixed pair order the finitely branching tree has no infinite branch, hence is finite and can be enumerated. The resulting bounded number of field operations gives the stated degree and height bounds.

Use these identities at the actual point with (6) for $\eta=1/16$. The right sides are $O(E h^{-1/2})$. The identity for $1$ is therefore impossible, and we have
$$
             |Y-\sigma u|+|Z-\sigma k|\le E h^{-7/16}.
$$
For $\sigma=1$ this gives $|d|+|j|\le E h^{-7/16}$. Hence $|B'|,|D'|,|Q|\le E h^{1/16}$. The exact syzygy
$$
             \mathcal Y B'-\mathcal V D'-(h+3)Q=0
$$
gives $|bB'-b^2D'-Q|\le E h^{-15/16}$. A nonzero value has modulus at least $E^{-1}h^{-1/8}$ by the cubic norm after clearing the fixed-power denominators in $M$. Thus $B'=D'=Q=0$ by independence. For $\sigma=-1$ the same reasoning gives $A=U=P=0$.

Either case gives the [two zero factors on one edge](quotient-phase.md#two-zero-factors-on-one-edge), which bound $h$ by a fixed effective power of $2M$. This proves Theorem 2 and hence (1). $\square$

The estimate excludes small reduced denominators uniformly over the full quadratic pencil. It leaves the individual case where every such choice has a large denominator. The width bound alone does not select a short combination realizing a small denominator.
