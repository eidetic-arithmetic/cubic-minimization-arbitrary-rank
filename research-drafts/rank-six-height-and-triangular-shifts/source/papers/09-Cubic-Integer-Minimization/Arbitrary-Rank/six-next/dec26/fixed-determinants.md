# Integer factors of the three edge determinants

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The cubic residuals](residue.md#1-one-edge) · [The shifted rank-six example](residue.md#2-the-fixed-example)

## 1. The square determinants cannot vanish late

Let $A$ be a positive integer that is not a cube, $a=\sqrt[3]A$, and $c,d$ distinct integers. Consider
$$
         y=a(h+c)+O(h^{-1/2}),\qquad z=a^2(h+d)+O(h^{-1/2})
$$
in integers, with given error constants. Write $H=\sqrt h$, $\delta=d-c$,
$$
  L=h+2c-d,\qquad G=A(L+3\delta),\qquad
  U=y^2-Lz,\quad V=z^2-Gy,\quad W=yz-LG .
$$
All three residuals are $O(H)$ by expansion.

**Theorem 1.** Outside a computable initial interval both $U$ and $V$ are nonzero. In particular
$$
       \gcd(y,z)\big(\gcd(L,y)+\gcd(G,z)\big)\ll H .             \tag{1}
$$
This applies to both edges of the shifted triangle without the mixed relation or any level condition. For example the reduced denominators of $y/L$ and $z/y$ have product $\gg h^{3/2}$, as do those of $z/G$ and $y/z$.

**Proof.** We prove the following general fact. Fix a positive rational noncube $R$, $\alpha=\sqrt[3]R$, and a nonzero rational $s$. Then integer solutions of
$$
             X^2=NY,\qquad X=\alpha(N+s)+O(N^{-1/2}),
                      \qquad N\to+\infty
$$
have effectively bounded $N$. Use positive integers $P,Q$ in lowest terms for $X/N$, so
$$
               N=g Q^2,\qquad X=g P Q,\qquad Y=g P^2.
$$
Here $g$ is a positive integer by $X^2=NY$. Cubing the estimate after division by $N$ gives
$$
            b=g(P^3-RQ^3)-3Rs Q=O(g^{-1/2}).                      \tag{2}
$$
Indeed the error of order $N^{-3/2}$ in the cube is multiplied by $gQ^3$. Clear fixed denominators by choosing an integer $J>0$ with $JR,3JRs$ integral. Then $Jb$ belongs to an effective finite set.

If $b=0$, put $F=J(P^3-RQ^3)\ne0$. Since $F\mid 3JRs Q$ and $\gcd(F,Q)\mid J$, we get $|F|\le |3JRs|J$. This gives finitely many irreducible cubic Thue equations, effective by Baker's theorem. The relation $gF=3JRsQ$ then fixes $g$.

If $b\ne0$, (2) bounds $g$. For each of the finitely many pairs $g,b$ we have the superelliptic equation
$$
           P^3=R Q^3+(3Rs/g)Q+b/g.                               \tag{3}
$$
The right side has at least two distinct roots, since its quadratic coefficient is zero and its linear coefficient nonzero. With three simple roots the classical effective theorem of Baker for superelliptic equations applies after clearing denominators by a cube. In the repeated-root case the roots are rational, one double and one simple. After clearing fixed denominators their two primitive linear factors have gcd dividing a nonzero fixed determinant. At primes outside a fixed list their valuations must be multiples of three. Thus each is a fixed cube-free factor times a cube, with only finitely many choices of the factors. Eliminating $Q$ gives a binary cubic Thue equation with nonzero right side or, in the reducible case, a difference of two cubes with fixed nonzero value after scaling. Both are effective.

Use the fact first with $(N,X,Y,R,s)=(L,y,z,A,\delta)$. For $V=0$ take $(G,z,y,1/A,-A\delta)$ since $z=(G-A\delta)/a+O(H^{-1})$. This proves nonvanishing. The products $\gcd(L,y)\gcd(y,z)$ and $\gcd(G,z)\gcd(y,z)$ divide $U,V$ respectively, including shared prime powers. This proves (1). $\square$

## 2. Rank one on the cross determinant

Even with (1), $W=0$ is a separate question. The following descent uses the exact shifts. For $A=2$ in the fixed example the parameters are $(c,d)=(-5,-4)$, and for $A=3$ they are $(-1,-2)$.

**Theorem 2.** Suppose $W=0$ outside the interval of Theorem 1. There are positive integers $u,v,P,Q$ with $\gcd(P,Q)=1$ and
$$
       L=uQ,\qquad y=uP,\qquad z=vQ,\qquad G=vP,\qquad
       Pv-AQu=B,\qquad B=3A\delta .                             \tag{4}
$$
In particular $\gcd(u,v)\mid B$. Define
$$
        C=uP^2-vQ^2,\quad D=v^3-A^2u^3,\quad T=Qv^2-Au^2P.
$$
Then $CD\ne0$. For this section $C,D$ are local to the rank-one parametrization. The data reduce to the three integers $u,v,T$ satisfying
$$
 D\mid vT+ABu^2,\qquad D\mid AuT+Bv^2,\qquad
                        T^2=B^2uv-CD,                             \tag{5}
$$
$$
 h^{1/3}\ll u\ll H,\qquad v=a^2u+O(u/h),\qquad
                         T=a B u+O(u/H),                         \tag{6}
$$
$$
 |D|\asymp u^3/h,\qquad 1\le |C|\ll H/u .                     \tag{7}
$$
In particular if $u\asymp H$ only a bounded list of cubics in $(u,v,T)$ occurs in (5). If $u$ is smaller, the integer determinant condition is accompanied by the gain
$$
             u\,|v-a^2u|\,|T-aBu|\ll (u/H)^3 .                   \tag{8}
$$

**Proof.** Reduce $y/L=P/Q$. The equality $yz=LG$ gives $Pz=QG$, hence (4). Now $U=uC$, $V=-vC$, so $C\ne0$ and $u\ll H$. Also
$$
      v/u=z/L=a^2(1+2\delta/L)+O(H^{-3}).
$$
Thus
$$
         D=2ABu^3/L+O(u^3/H^3).
$$
This is nonzero since $A^2$ is not a cube, and $\delta\ne0$ gives both bounds in (7) for $D$. In particular $u\gg h^{1/3}$. Direct expansion, using $Pv-AQu=B$, gives
$$
    vT=DQ-ABu^2,\qquad AuT=DP-Bv^2,\qquad
    B^2uv-T^2=(uP^2-vQ^2)D .
$$
The first identity gives $vT=ABu^2+O(u^2/H)$, proving (6) including the sign of $B$. The remaining conclusions follow by multiplication. $\square$

**Reconstruction.** For any integers $u,v,T$ with $u,v>0$, $D\ne0$, retain the two divisibilities in (5). Compute
$$
               Q=(vT+ABu^2)/D,\qquad P=(AuT+Bv^2)/D.
$$
Then $Pv-AQu=B$ identically. Test $P,Q>0$, coprimality, and use (4) with $h=uQ-2c+d$. This gives $W=0$ and recovers the unique candidates $y,z$. The square relation in (5) holds automatically with the indicated $C$. Test the original errors and any grid or level conditions. No assumption that $D$ is square-free or coprime to $A$ enters.

The factor $u$ is the actual gcd of $L,y$. The gain in (8) must be used together with the congruences. In particular applying an ineffective product bound to (8) would still leave the case $u=H^{1-o(1)}$.

## 3. The other cross determinant on the fixed grid

Put $r=h+c$, $s=h+d$ and $J=yz-Ars=W-2A\delta^2$. On the grid of [the fixed example](residue.md#2-the-fixed-example), $6\mid h,y,z$ on each edge. Hence $J\equiv-4\pmod6$ on the $2$ edge and $J\equiv-6\pmod{18}$ on the $3$ edge. In particular $J\ne0$. It follows that
$$
             \gcd(y,Ar)\gcd(z,s)\le |J|,\qquad
             \gcd(z,Ar)\gcd(y,s)\le |J| ,
$$
and one can put the factor $A$ on $s$ instead. All these bounds are $O(H)$.

The [exact checks](check_fixed_determinants.py) expand the factor and descent identities and check reconstruction including nonprimitive $u,v$. The bounds here do not yet exclude a late visit with all determinants nonzero, or every case of (5).
