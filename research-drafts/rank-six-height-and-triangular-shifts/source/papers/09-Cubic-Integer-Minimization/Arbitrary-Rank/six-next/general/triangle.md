# A shifted nonic with no further bounded polynomial observations

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026

## 1. What persists at rank six

Consider the six coordinates of the [nonic example in *Norm Faces and Nonic Nodes*, §4](https://github.com/Jason1649/Math/blob/197a99776e554e558971156270d96a90d2cbac42/research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Cubic-Integer-Optimization/10-Recession-Dimension-Five/Addendum-Norm-Faces-and-Nonic-Nodes/manuscript.tex#L130-L153). At a rational translate, two different cubic fields give an effective last height by linear forms in logarithms. The effect of a nontrivial shift is much stronger than losing those two field projections.

Let $a,b$ be the positive real cube roots of positive rational numbers $A,B$ with $[\mathbb Q(a,b):\mathbb Q]=9$. Use a symmetric matrix with diagonal entries $h,z,v$ and off-diagonal entries $x,w,y$ on the oriented cycle $01,12,20$. Its marked direction is the square of $(1,a,b)^t$. In the proof use normalized entries
\[
  P=(h,z/a^2,v/b^2),\qquad M=(x/a,w/(ab),y/b)
\]
and indices modulo three. Rational polynomials and rational points always refer to the **original** entries. Put
\[
 N_i=N(P_i,M_i,P_{i+1}),\qquad N(r,s,t)=r^3+s^3+t^3-3rst,
 \qquad C=\sum_i k_i N_i ,\quad k_i\in\mathbb Q_{>0}.
\]
Each $N_i$ is rational. Write $p$ for the marked direction, which has all normalized entries one. The Hessian of $C$ at $p$ is positive transverse to the ray since its quadratic form is a positive sum of squares of pair differences within each triple. On the nonnegative orthant $C\ge0$ with this unique zero ray, by the arithmetic-geometric mean inequality.

Let $f=C+Q+L+c$ be rational with terms grouped by degree. Suppose $Q(p)=0$ and the coefficient of $t$ in $f(tp+u)$ has minimum zero. Its minimizing $u$ is unique modulo $p$. Write $u_*$ for one choice and assume that $u_*+\mathbb R p$ contains no rational point.

**Theorem 1.** The rational polynomials bounded on the real tube
\[
         tp+u_*+O(t^{-1/2}),\qquad t\to+\infty,
\]
of any fixed positive radius are precisely $\mathbb Q[f]$. More strongly, fix any rational $l>f(u_*)$. If a rational polynomial is bounded on the end of $f=l$ at this ray, it is constant modulo $f-l$. It suffices to use an open patch of the limiting real ellipsoid of rescaled errors and the level branches approaching it.

If the product of the coefficient conjugates of an algebraic polynomial is bounded on such a level patch, the polynomial restricts to a constant on the entire level. In particular a bounded norm cannot furnish a varying unit on this end, even after changing fields and taking arbitrary degrees.

Both assertions concern the **real** end. Integrality may force additional relations. The theorem places no restriction on observations with variable denominators. It leaves a classical last height open. For comparison, [the seven-coordinate calculation](../unit-phase.md#1-the-arithmetic-theorem) uses a bounded norm and five further readings. On the [primitive centered nonic](https://github.com/Jason1649/Math/blob/197a99776e554e558971156270d96a90d2cbac42/research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Cubic-Integer-Optimization/10-Recession-Dimension-Five/Addendum-Angular-Fibers-of-the-Primitive-Nonic/Angular-Fibers-of-the-Primitive-Nonic.tex#L238-L276) the bounded homogeneous algebra has four generators. The collinear triples here change its base curves. A shifted level requires a further calculation.

An example with no mixed terms in the notation below is
\[
  A=2,\quad B=3,\quad
  f=N(P_0-1,M_0,P_1)+N_1+N_2-\tfrac34 h .
\]
Here $k_i=1$ and (4) below gives the normalized center $P=(0,-2/3,-1/3)$, $M=(-5/6,-1/2,-1/6)$. Its value is $-3/8$. The integer point with $h=1$ and all other entries zero has value $1/4$. The shift obstruction holds at **every** rational level above contact. This is a bounded-below rational orthant problem. Outside a small cone the leading term dominates. In the cone Taylor expansion gives $f(tp+u_*+y)=t q(y)+f(u_*+y)$ on a transverse complement with $q$ positive definite. Take the cone narrow enough to absorb the cubic remainder for large $\|y\|$. The same argument applies to all inputs of the theorem.

## 2. The stationary classes and a diagonal plane cubic

Set $K_{ij}=a^i b^j\mathbb Q$ with exponents taken modulo three. These nine lines are independent and multiply by adding indices. The six lines seen by rational linear forms at $p$ have indices $00,20,02,10,11,01$. Their sum is denoted by $V$.

**Theorem 2.** After rational translation in the original coordinates every $f$ above has the form
\[
 f=\sum_i k_i N(P_i-\tau_i,M_i,P_{i+1})
      +\sum_i d_i(P_i M_{i+1}-M_i M_{i-1})+L'+c',                 \tag{1}
\]
where the two lists of coefficients lie respectively in
\[
  (K_{00},K_{10},K_{01}),\qquad (K_{11},K_{21},K_{12}).
\]
Their six parameters are unique modulo rational translation. Put $s=\sum_i 1/k_i$. A rational $L'$ giving zero minimum for the coefficient of $t$ exists exactly when
\[
          \tau\times d=\frac{s}{6}(d_0^2,d_1^2,d_2^2).            \tag{2}
\]
It is then unique. The stationary line contains a rational point exactly when $\tau=d=0$. In particular $d=0$ allows every $\tau$, while a nonzero $d=ab(e_0,a e_1,b e_2)$ occurs exactly for the nonzero rational solutions of
\[
                 e_0^3+A e_1^3+B e_2^3=0 .                    \tag{3}
\]
Thus the general obstruction is present even when (3) has no rational projective point. For $A=2,B=3$ the choice $(1,1,-1)$ gives a mixed example.

**Proof.** The space of rational quadratics killing $p$ has dimension $21-9=12$, since products of two coordinates reach all nine lines. The nine partials of the separate $N_i$ in their own triples together with the three displayed mixed differences, scaled into rational polynomials, form a basis. Indeed each partial has a distinct product of two different coordinates in its own triple, and the six mixed products lie outside those triples. A translation of the three midpoint coordinates kills their three partials. Each vertex occurs twice. Use its translation to remove the partial at the incoming edge, leaving a single shift at the outgoing edge. This gives (1) and uniqueness. A rational stationary center would make the translated quadratic gradient vanish at $p$, hence the quadratic vanish by rational independence. The converse follows from the zero minimum condition.

For the coefficient of $t$ write $(P_i,M_i)$ now for the normalized offsets and put
\[
 e_i'=P_{i+1}-P_i+\tau_i,\quad
 m_i=M_i-(P_i+P_{i+1})/2,\quad
 g_i=d_{i-1}-d_i-d_{i+1}.
\]
The coefficient is
\[
 L'(p)+\sum_i\left(\tfrac94 k_i(e_i')^2
                +3 k_i(m_i+\tau_i/2)^2+g_i m_i\right).
\]
Its minimizer, writing $T=\sum_i\tau_i$, satisfies
\[
      e_i'=T/(s k_i),\qquad
      m_i=-\tau_i/2-g_i/(6k_i).                                 \tag{4}
\]
Its minimum is
\[
    L'(p)+\frac{9T^2}{4s}
            -\sum_i\left(\frac{g_i^2}{12k_i}+\frac{g_i\tau_i}2\right).
\]
The square of $T$ and all products $d_i d_j$ with $i\ne j$ lie in $V$. Project the last two terms onto the lines of $d_0^2,d_1^2,d_2^2$, respectively $22,12,21$. The result is zero exactly in (2). Taking the dot product with $d$ gives (3). Conversely if $d\ne0$ satisfies (3), all entries are nonzero by the degree assumption. Take
\[
     \tau_0=0,\quad \tau_1=-s d_2^2/(6d_0),\quad
                       \tau_2=s d_1^2/(6d_0).
\]
These have the required indices and solve (2). The remaining freedom is addition of $\lambda d$ for $\lambda\in K_{22}$. This proves the theorem. In particular the hypothesis in Theorem 1 forces some $\tau_r\ne0$.

## 3. The homogeneous calculation at the nine marks

Work over the algebraic closure. In normalized coordinates put
\[
 D=\det\begin{pmatrix}P_0&M_0&M_2\\ M_0&P_1&M_1\\ M_2&M_1&P_2\end{pmatrix},
 \qquad F=(N_0,N_1,N_2,D).
\]
The marks in $\mathbb P^5$ are the nine squares $p(u)=uu^t$ for $u=(1,u_1,u_2)$, with cube roots of unity as entries. They are the conjugate directions. Let $Y$ be either $\mathbb P^5$ or $C=0$. Write $H$ for the corresponding vector target, either four-space or $\sum k_i F_i=0$ with $i=0,1,2$.

**Lemma 3.** A nonzero degree-$n$ homogeneous section on $Y$, represented by a polynomial, with ordinary local order at least $\lceil 2n/3\rceil$ at all nine marks has $n=3m$ and is $R(F)$ on $Y$ for a homogeneous polynomial $R$ of degree $m$ on $H$.

**Base curves.** The factors of $N_i$ have equations
\[
             P_i+\zeta_i M_i+\zeta_i^2 P_{i+1}=0,\qquad
                                  \zeta_i^3=1.
\]
The common zero set of the three norms is the union of 27 planes. Acting by diagonal congruence by cube roots of unity reduces their triples of factors to $(1,1,z)$ with $z=\prod\zeta_i$. A plane contains the marks for which $\zeta_i u_{i+1}/u_i\ne1$ for every $i$.

For $z=1$ there are two marks. The determinant restricts to
\[
   -3(P_0+P_1+P_2)(P_0 P_1+P_1 P_2+P_2 P_0).
\]
The line joins the marks and the smooth conic passes through them, with different tangents. For $z\ne1$ there are three marks. Any three distinct Veronese points are linearly independent, by separating each with a product of two lines in the plane of the original points. The restricted determinant is nonzero (at $(1,1,0)$ in the $P$ coordinates it is $-3z$ with $M_2=-z^{-1}P_2-zP_0$). It is singular at the three marks, hence is the triangle of their joins.

A pair of marks belongs to one plane if the three entrywise ratios of their $u$ vectors are distinct, and two planes if just two ratios agree. This follows by choosing the edge factors. There are nine single secants and 27 double secants. The latter share exactly one edge index $i$ at which two factors of $N_i$ vanish. On every open secant the differential of $F$ is a scalar multiple of its differential at the sum of the endpoints, by the vanishing of all first derivatives at the endpoints. On a single secant it has rank four. Indeed at a general point the three chosen factors have independent gradients and the restricted determinant cuts a simple line. On a double secant it has rank three, with image $F_i=0$. By symmetry use the line joining the squares of $(\omega,1,1),(\omega^2,1,1)$ for a primitive cube root $\omega$. At its difference point $P=(1,0,0), M=(-1,0,-1)$ the gradients of $N_0,N_2$ are independent, and $\partial D/\partial M_1=2$ while $dN_1=0$.

On the normalized conic further edge factors vanish only at the marks and the three coordinate vertices in $P$. Indeed such a factor cuts a line through the corresponding coordinate vertex and one of the two marks. In particular it is transverse to the conic there. At each coordinate vertex just one double secant meets the conic, transversely, as in the difference point above. The other two incident edges have unique factors there. Equivalently the two marks giving that difference are forced by the two equal ratios and the remaining two edge factors. The nine conics have 27 such incidences and symmetry is transitive on the double secants. No two conics meet away from the marks because at a vertex only one choice of the additional edge factor gives product one. Distinct secants are disjoint away from common endpoints. Indeed any four of the plane marks impose independent conditions on quadrics since no four are collinear, and the same independence separates their secant directions at a shared endpoint. Here no four are collinear because they form a reduced intersection of two cubics without a common component.

Blow up the nine marks in $\mathbb P^5$. Write $J$ for the pullback hyperplane, $E$ for the sum of exceptional divisors and $L_0=3J-2E$. The four sections of $L_0$ have no extra base curves on $E$. At a mark choose one of the two vanishing factors on each edge. Their joint tangent plane in the affine cone, modulo the marked line, gives a projective line of directions. On it the initial quadratic of $D$ cuts the two directions already found, either a secant and a conic or two secants. This also shows that all the indicated curves separate above the marks. A conic direction lies on no additional factor by transversality, so the differential of the four transformed sections there has rank four. At a secant direction its restriction to $E$ has the same rank and image as on the open secant, by polarizing the quadratic terms at the mark. Thus the only points with rank less than four are on double secants, with the indicated hyperplane images.

**The surface.** For a general $[t]\in\mathbb P(H)$ take the intersection $S$ of the three transformed cubics expressing $F\in\langle t\rangle$. In the case $Y=\{C=0\}$ one of these equations may be taken to be the transform of $C$. This transform is smooth. Indeed the derivatives in $M_i$ at a singular point of $C$ would give $M_i^2=P_iP_{i+1}$. Write $P_i=r_i^2$ and $M_i=\epsilon_i r_i r_{i+1}$ with signs $\epsilon_i$. The remaining derivatives at nonzero $r_i$ give the signed weighted graph Laplacian on $r_i^3$, restricted to the nonzero indices with zero extension. Its Hermitian form is $\sum k_i|r_i^3-\epsilon_i r_{i+1}^3|^2$. Thus all $r_i$ are nonzero, the signs can be absorbed in them, and the projective point is a mark. There the quadratic part is nondegenerate in the five projective variables. In particular $C$ is absolutely irreducible since a reducible hypersurface here has a positive-dimensional singular set.

The map off the base is onto $\mathbb P(H)$. Three homogeneous equations in $\mathbb P^5$ cut dimension at least two while the base has dimension one. Generic smoothness off the base now applies on the indicated smooth ambient variety. Along the base the differential calculation gives smoothness for $t_i\ne0$ for all three norm coordinates. The intersections with $E$ have dimension at most one for a general target. On each exceptional $\mathbb P^4$ the four quadrics have finite base, so cutting by three of their combinations leaves no surface, since a fourth equation would still meet it in positive dimension. Consequently the surface has no extra components introduced by blowing up. It is geometrically integral. Before the blowup its complete intersection is smooth off the marks, and a general hyperplane section avoiding them is connected by the complete intersection theorem, hence cannot separate two components. These arguments also hold at the geometric generic target.

By adjunction $K_S=L_0|_S$. On $S$ a nonzero member of the four sections has divisor the nine single secants, 27 double secants counted twice and nine conics counted once. Indeed the complete intersection of all four cubics before blowing up has degree 81. Its degree is exhausted by $9+2\cdot27+2\cdot9$, since rank three forces at least double multiplicity on the double secants. There is no extra curve on $E$. The secants have $L_0$-degree $-1$, the conics degree two, so their self-intersections by adjunction are $-1,-4$ respectively.

Any effective divisor of class $mL_0|_S$ contains each single secant at least $m$ times. In each group consisting of a conic with its three double secants, let $c$ be the conic multiplicity and $b_j$ the line multiplicities. Intersecting with each line gives $-m\ge-b_j+c$. Intersecting with the conic gives
\[
           2m\ge-4c+\sum_j b_j\ge3m-c .
\]
Hence $c\ge m$ and $b_j\ge2m$. Subtraction leaves an effective linearly trivial divisor, necessarily zero.

**Conclusion of the lemma.** Cube the given section. On the blown-up $Y$ its quotient by the exceptional factor of multiplicity $2n$ is regular by the local order hypothesis. On a general $S$ this is a section of $nL_0$. Its divisor is the one just determined, hence the simple secants force $3\mid n$. The original section divided by $N_0^{n/3}$ is constant on the geometric generic fibre. It descends to a rational function on $\mathbb P(H)$ by geometric integrality. Thus the original section is a homogeneous rational function of $F$ of degree $n/3$. It has no denominator in lowest terms. Indeed every nonzero vector in $H$ occurs as $F$ on the affine cone over $Y$, by surjectivity and rescaling. A zero of a denominator factor outside the numerator would contradict the cleared identity. This proves Lemma 3.

## 4. Matching one lower degree at both ends of a secant

Let $G$ be rational and bounded on the tube or on the indicated level patch. In the level case reduce modulo $f-l$ to a representative of least degree $n$. Thus its highest part is nonzero on $C=0$. Suppose $n>0$.

Write $s_0$ for the homogenizing variable, distinct from the scalar $s$ in (2). Near each mark $p_i$ work with local coordinates
\[
                X=p_i+s_0 u_i+z ,
\]
taking $u_i$ to be the corresponding conjugate of $u_*$ with first coordinate zero and $z$ transverse in the same chart. Give $s_0$ weight two and each $z$ weight three. The homogenization of $G$ has weighted order at least $2n$ at every mark, in the local ring of the level when a level is imposed.

Here are details about that last qualification. At the physical site, without a level, substitute $s_0=r^2$, $z=r^3 Z$ for bounded real $Z$. Each lower weight must vanish on an open ball. On the level the initial equation is
\[
             q(z)+(f(u_*)-l)s_0^3=0
\]
with $q$ positive definite. At $r=0$ the rescaled equation cuts the smooth real ellipsoid in $Z$. Each point of its open patch lifts to a real analytic arc by the implicit function theorem. The first term of weight below $2n$ must vanish on that patch. The ellipsoid is Zariski dense in the irreducible affine quadric, so the weighted homogeneous term is divisible by the initial equation. This follows by homogenizing over $s_0\ne0$ and using that the equation is prime and does not divide $s_0$. Subtract the corresponding multiple of the full local equation and iterate through finitely many weights. All memberships transport by conjugation. No real positivity is needed at the other marks.

Putting $s_0=0$ gives the hypothesis of Lemma 3 on the highest part. Thus $n=3m$ and we can take the highest part to be exactly $R(F)$ by subtraction of multiples of $f-l$ if necessary. Here and below the normalized coordinates are just one fixed algebraic coordinate change after transporting the local statements. Let $Q_1$ be the resulting homogeneous part of degree $3m-1$. At every mark,
\[
     Q_1 + \partial_{u_i} R(F)
         \quad\text{has order at least }2m\text{ on }Y.            \tag{5}
\]
Indeed $R(F)$ already vanishes to ordinary order $2m$ in the ambient coordinates. In the level case, in the preceding weighted identity the multiplier of the full local equation at $s_0=0$ has ordinary order at least $2m-2$, since the equation there has order two. Its derivative in $s_0$ multiplies $C$, and the $s_0$ derivative of the equation is of ordinary order at least two by stationarity of the shift. This proves (5) by taking the coefficient of $s_0$. The full tube case follows immediately by the same weight count.

Take two distinct marks $p_i,p_j$ and put $B_{ij}=dF_{p_i+p_j}$. This linear map kills both endpoints. We claim
\[
       dR_{\xi}\big(B_{ij}(u_i-u_j)\big)=0
             \qquad(\xi\in H\cap\operatorname{im} B_{ij}).         \tag{6}
\]
In the level case the vector in parentheses lies in $H$ by the stationarity equations at the two ends. Indeed the two values of $d C_{p_i+p_j}(u_i)$ and $d C_{p_i+p_j}(u_j)$ are the same negative mixed second derivative of the quadratic part of $f$ on $p_i,p_j$.

To verify (6), use homogeneous coordinates $X=U p_i+V p_j+Z$ with $Z$ in a linear complement. The part of $F$ linear in $Z$ is $UV B_{ij}(Z)$. By (5), $Q_1$ has order at least $2m-1$ at both ends on $Y$. In the ambient case this leaves no terms of $Z$-degree below $m-1$. At degree $m-1$ only $U^m V^m$ times a form in $Z$ is possible. The respective coefficients at the two ends prescribed by (5) are
\[
    -dR_{B_{ij}(Z)}(B_{ij}u_i),\qquad
    -dR_{B_{ij}(Z)}(B_{ij}u_j).
\]

For the level case make the same comparison modulo $C$. Write $C=UV\ell(Z)+O(Z^2)$. The linear form $\ell$ is nonzero on the complement because the open secant is smooth on $C=0$. Successively remove the terms of $Q_1$ of $Z$-degrees $j<m-1$ by subtracting homogeneous multiples of $C$. To justify this, suppose smaller degrees already vanish. Locally at $U=1$ write $Q_1=C A$ modulo ordinary order $2m-1$ in $(V,Z)$. In $Z$-degrees below $j-1$, the multiplier $A$ is zero through ordinary degree $2m-4$. Indeed its component of $Z$-degree $h<j-1$ enters the $Z$-degree $h+1$ equation via the nonzero term $V\ell(Z)$. Earlier components multiplied by terms of ordinary order at least two have already vanished through ordinary degree $2m-2$. Thus the degree-$j$ part of $Q_1$ at this end, through ordinary degree $2m-2$, is divisible by $V\ell(Z)$. The other end gives divisibility by $U\ell(Z)$. A term $U^a V^b$ of $Z$-degree $j$ has $a+b=3m-1-j$. For $j<m-1$ at least one of $a,b$ is greater than $m$. Therefore each such coefficient is divisible by $\ell$ and terms with $ab=0$ vanish. Subtract $C$ times the resulting quotient by $UV\ell$. This proves the induction. At $j=m-1$ the same argument leaves only $U^mV^m$ modulo $\ell$. Applying it to (5) at ordinary degree $2m-1$ identifies this coefficient modulo $\ell$ with both expressions displayed above. The comparison is unchanged by using $U=1$ or $V=1$ in place of the original chart, since the expressions in (5) are homogeneous of the same degree. This proves (6).

## 5. Why only the cost remains

We give the character calculation in (6). All maps use the same normalized coordinates. Write $(w_0,w_1,w_2)$ for cube roots of unity with $w_0=1$. Put $q_i=w_i^2$ in this section only. Take the chord from $p(1)$ to $p(w)$ and all its simultaneous translates by diagonal congruence $X\mapsto\operatorname{diag}(u)X\operatorname{diag}(u)$ with $u_0=1$. The $N_i$ are invariant and $D$ scales by $\lambda(u)=(u_0u_1u_2)^2$.

In the coordinates before this simultaneous congruence, the shifted endpoints are calculated by (4). At the first mark replace $\tau_r$ by $u_r\tau_r$ and $d_r$ by $u_r d_r/\lambda(u)$. At the second mark do the same with $uw$ in place of $u$ and then act by the diagonal congruence for $w$. This follows by conjugating $a,b$ independently and using the six coefficient lines in (1). Therefore the vector in (6), as a function of $u$, separates into the nine distinct characters
\[
    u_r,\qquad u_r/\lambda(u),\qquad u_r\lambda(u)
                     \qquad(r=0,1,2).
\]
Each character coefficient separately satisfies (6) because the image is the same coordinate space for every translated chord. In particular the last three characters come only from a $\tau_r$ contribution to the determinant coordinate.

Fix $r$ with $\tau_r\ne0$. The norm coordinates of the $u_r$ coefficient come only from $\tau_r$. Up to a common nonzero factor they are
\[
          \frac{q_{i+1}-q_i}{k_i}
            \left(1-\frac{q_{i+1}+q_i}{q_r}\right),
                            \qquad i=0,1,2.                       \tag{7}
\]
For clarity, on an edge with different endpoint ratios the gradient of $N_i$ at the sum of the marks is a common nonzero scalar times $(q_i,w_iw_{i+1},q_{i+1})$. This follows by differentiating $N$ and using $q_i+w_iw_{i+1}+q_{i+1}=0$. In (4) the change to the outgoing endpoint $P_i$ by subtraction of $\tau_i$ cancels in the difference of the two shifts, because $q_i w_i=1$. The remaining midpoint is the average of the adjusted endpoint offsets for this contribution. Its endpoint difference is $\tau_r/(s k_i)$ at the first mark and $w_r\tau_r/(s k_i)$ at the second, before acting by $w$. The two contractions therefore use $q_{i+1}-q_i$ and $w_r(q_{i+1}^2-q_i^2)$, giving (7). At equal ratios both sides vanish. Each entry with unequal ratios is nonzero, as the sum of two distinct cube roots is the negative of the third.

For a single secant take $w=(1,\omega,\omega^2)$. The gradient of $D$ is a nonzero multiple of the pairing with $ww^t$, since $w$ is the kernel of the sum of the two squares. In the offset variables its pairing is
\[
                 2\sum_i w_i w_{i+1}m_i .
\]
The $u_r\lambda(u)$ coefficient of the difference is thus a nonzero multiple of
\[
             -\tau_r w_r w_{r+1}(1-w_r^2 w_{r+1})\ne0.
\]
Consequently $R$ is independent of the determinant. It is invariant under translation by the vector (7) on this single secant, which has all three coordinates nonzero. Here we use characteristic zero and (6) on the whole target $H$.

On a double secant with equal ratios along edge $j$, (6) gives invariance in another direction (7), initially only a vanishing directional derivative on the hyperplane $F_j=0$ in $H$. It holds everywhere, since we can move any argument into this hyperplane along the first invariant direction. The two vectors (7) are independent and both satisfy $\sum k_i\xi_i=0$, directly by telescoping. Together with the determinant direction they span exactly that hyperplane in four-space.

On a level this forces $R$ constant, impossible for $m>0$. On the tube $R$ is a scalar multiple of $C^m$. The scalar is rational in the original coordinates. Subtract this multiple of $f^m$, still bounded on the tube, and induct on the degree. This proves both ring assertions.

Finally take the product of all coefficient conjugates of an algebraic polynomial, using a finite normal field. If bounded on a level patch it is constant modulo $f-l$. Over the algebraic closure the affine level ring is a domain with only constant units. Indeed its total degree filtration has associated graded ring defined by the absolutely irreducible $C$. If the product is zero, one factor vanishes on the level, hence every conjugate does. Otherwise each factor is a unit. This proves the assertion for algebraic observations. On the full tube the corresponding conclusion is membership in the algebraic polynomial ring in $f$, by unique factorization. Every $f-l'$ is absolutely irreducible for the same leading-term reason.

## 6. Scope of the obstruction

The [finite checks](check_triangle.py) reproduce the energy projections, the planes and pairs of marks, the gradient rows and the character test. The proof is classical and uses neither a numerical Subspace bound nor independence of logarithms. It decides exactly which shifted classes in (1) have the two original norm returns, and explains why switching to another bounded polynomial or bounded algebraic norm cannot treat any of the remaining classes on a supercritical level. The rational-center decision uses the two cubic fields from the first paragraph. The conclusion about other classes is a restriction on a method. It gives no bound for an integer point by itself.

The example also tests a decision method combining these observations on real branches with a separate congruence test. Choose a rational level attained at any lattice point with value above contact. Such values exist since the dominant cubic is positive off the marked ray. Every bounded rational reading then has the same value at that point and on the entire level tail. Every fixed modulus allows arbitrarily large representatives of the point's residue, while the real branch permits arbitrarily large heights. Tests of just these separate conditions cannot stop. This leaves room for joint constraints using the height of a denominator, the size of an unbounded reading, or derivatives at an actual lattice point.
