# A large denominator forced by the shifted triangle

Jason Gray and Nick Etz · 27 December 2026 · Research draft with mathematical and writing assistance from OpenAI Codex

[Fixed triangle and width](../dec26/fixed-height.md#an-explicit-width) · [An earlier use of the complex phase](../unit-phase.md#3-no-moving-phase) · [Exact identities](check_quotient_phase.py)

## The height bound

Let $a=\sqrt[3]2$, $b=\sqrt[3]3$, $\gamma=ab$. On the integer triangle write the entries in the order $n,X,Z,Y,V,W$. The extra rational reading we use is
$$
                      \frac{12ZV}{2n-1}.
$$

**Theorem 1.** On the nonnegative integer orthant with $f\le1/4$ and $n\ge1$ one has
$$
            n\le\left(2\frac{2n-1}{\gcd(2n-1,12ZV)}\right)^{C}
                                                                    \tag{1}
$$
for an absolute effective $C$. In particular one obtains a classical last height whenever $2n-1$ divides $12ZV$. No vanishing of a determinant is assumed.

Here is the width version, which also controls changing rational grids. Use real $h\ge1$, $B,M\ge1$, and suppose all seven readings
$$
            h,\quad ax,\quad a^2z,\quad by,\quad b^2v,\quad
                 \gamma w,\quad \gamma^2g,\qquad g=zv/h             \tag{2}
$$
are rational with **individual** denominators at most $M$. Suppose
$$
       (x,z,y,v,w)=h\mathbf 1+(-2,-1,2,1,0)
                     + h^{-1/2}(r,i,d,j,b_0),\qquad
       \|(r,i,d,j,b_0)\|_\infty\le B .                              \tag{3}
$$
Then $h\le(2BM)^{C}$ for an absolute effective $C$. The proof uses classical linear forms in logarithms. It requires no effective Subspace Theorem.

Indeed for (1) take $h=6n-3$ and
$(ax,a^2z,by,b^2v,\gamma w)=6(X,Z,Y,V,W)$. The [width estimate](../dec26/fixed-height.md#an-explicit-width) gives (3) with a fixed $B$ above an absolute threshold. The last reading in (2) is exactly the displayed quotient, giving (1) on increasing the constant.

The source of the extra information is a unit in $\mathbb Q(\gamma)$. Two original coordinates already give $h,w=h+O(B/\sqrt h)$. The quotient supplies a third with the required alignment, since
$$
                   g=h+h^{-1/2}(i+j)+O(B^2/h).
$$
A quartic and three other scalar conditions constrain the arguments of the two small conjugates. The fact that the last reading is an **exact quotient**, including its denominator, is used in this step.

## Five bounded readings

Write $N(p,q,r)=p^3+q^3+r^3-3pqr$ and set $J=xz$, $K=yv$, $L=wg$. Use the following numbers:
$$
\begin{aligned}
 c&=(J-h(h-3))(K-h(h+3))/h,\\
 e&=(hx-z^2)(hy-v^2)/h,\\
 q_0&=N(h,w,g),\\
 F&=N(h-3,x,z)+N(z,w,v)+N(v,y,h+3)-27h,\\
 \lambda&=F-q_0+3(c+e),\\
 P&=J^2+K^2+L^2-2(JK+KL+LJ)+18(h^2-J-K+L)\\
 &\qquad+h\left(3J-3K+xyg+2zvw-
                 (x^3+2z^3+y^3+2v^3+2w^3+g^3)/3\right)\\
 &\qquad-x^3-z^3+y^3+v^3+xyw^2+xv^2g+z^2yg,\\
 R&=-P/3-18 .
\end{aligned}                                                        \tag{4}
$$
For $c,e$ the apparently large denominator disappears by the two exact identities
$$
\begin{aligned}
 c&=h^3-h(J+K+L)-9h-3J+xyg+zvw+3K,\\
 e&=hxy-hg^2-xv^2-z^2y+2zvg .
\end{aligned}                                                        \tag{5}
$$
These follow on inserting $hg=zv$. Therefore $c,q_0,F,R$ are rational and $e\in \gamma^{-1}\mathbb Q$, each with denominator at most $(2M)^{O(1)}$ after removing the indicated fixed radical. This can also be checked by adding the exponent pairs of $a,b$ modulo three within each monomial.

Put
$$
\begin{aligned}
 A&=r+i,& B_1&=d+j,& C_1&=r-2i,& D_1&=d-2j,\\
 u&=A+B_1,& k&=C_1+D_1,& Y_1&=A-B_1,& Z_1&=C_1-D_1,\\
 T&=b_0-(u-k)/6.
\end{aligned}
$$
Write $E=(2BM)^{O(1)}$, allowing the absolute effective exponent to increase at each use. In the next display $\simeq$ means equality with error at most $E h^{-1/2}$. Direct expansion in (3) gives
$$
\begin{aligned}
 Y_1^2&\simeq u^2-4c,& Z_1^2&\simeq k^2-4e,\\
 12T^2&\simeq4q_0-(u-k)^2,& u^2+uk+k^2&\simeq\lambda,\\
 6R&\simeq Y_1(4u+5k-12T)-Z_1(u+2k).
\end{aligned}                                                        \tag{6}
$$
For example $c\simeq AB_1$, $e\simeq C_1D_1$ and $i+j=(u-k)/3$. The [symbolic check](check_quotient_phase.py) verifies every displayed leading term, including the cancellation of the positive powers of $\sqrt h$ in the quartic.

All five numbers $c,e,q_0,\lambda,R$ have bounded degree and absolute logarithmic Weil height $O(\log(2BM))$ by (4)–(6). In addition $q_0>0$ for $h$ greater than a suitable $E$. Indeed $h+w+g>0$ there and $h,w$ cannot be equal by irrationality of $\gamma$. Thus $q_0\ge E^{-1}$. We henceforth take $h$ larger than any fixed power of $2BM$ needed in the estimates.

## Fixing a phase by one polynomial

We show that $u-k$ is within $E h^{-1/64}$ of an algebraic number of bounded degree and height $O(\log(2BM))$. All degrees here and below are bounded by absolute effective constants.

If $\lambda=0$, positive definiteness in (6) gives $u,k=O(E h^{-1/4})$. Negative $\lambda$ is impossible by the same comparison and the lower bound for a nonzero algebraic number of bounded degree and given height. Suppose $\lambda>0$. In the function field of the complex conic
$$
                         U^2+UK_1+K_1^2=\lambda                   \tag{7}
$$
take the square roots
$$
      Y^2=U^2-4c,\qquad Z^2=K_1^2-4e,\qquad
      12S^2=4q_0-(U-K_1)^2 .
$$
The equation to check on this conic is
$$
                Y(4U+5K_1-12S)-Z(U+2K_1)=6R .                     \tag{8}
$$

**First suppose $\lambda\ne q_0$.** Then $S$ is not in the conic function field. In the coordinates $l=U-K_1$, $m=U+K_1$ the equation is $3m^2=4\lambda-l^2$, and $4q_0-l^2$ has simple zeros away from the branch points since $q_0>0$. Extend the sign change on $S$ to the field of all three square roots while fixing the conic. It sends $Y,Z$ to $\sigma Y,\tau Z$ for signs $\sigma,\tau$.

If (8) holds identically, subtract its transform. For $\tau=1$ this forces $4U+5K_1=0$ or $S=0$ identically, both impossible. For $\tau=-1$ it forces one of
$$
           Y^2(4U+5K_1)^2=Z^2(U+2K_1)^2,\qquad
           144Y^2S^2=Z^2(U+2K_1)^2 .
$$
At a point at infinity put $K_1/U=\omega$ with $\omega^2+\omega+1=0$. After division by $U^4$ the two left sides and the common right side give respectively
$$
                -9+15\omega,\qquad36\omega,\qquad3+3\omega ,
$$
which are distinct. Thus (8) is never an identity.

**Next suppose $\lambda=q_0$.** By (4) and (5), $e$ is rational in this case, forcing $e=0$ since $e\in\gamma^{-1}\mathbb Q$. Here $S=\pm(U+K_1)/2$ and $Z=\pm K_1$. If $c\ne0$ and $c\ne\lambda/3$, the function $U^2-4c$ has simple zeros on the conic, so (8) cannot be an identity. Indeed the branch values of projection to $U$ have $3U^2=4\lambda$. For $c=\lambda/3$ one has $3Y^2=-(U+2K_1)^2$. The left side of (8) is then a nonzero homogeneous quadratic divisible by $U+2K_1$. It cannot be proportional to $U^2+UK_1+K_1^2$, as that linear form is not a factor. Nonvanishing follows also from the nonzero $U$ coefficient in $4U+5K_1-12S$.

It remains here to treat $c=e=0$. The two factorizations in (4) provide actual zero factors. If the factors come from the same edge, we give a direct bound below. Otherwise one may take zero factors from opposite edges. Their leading terms give $Y_1\simeq \sigma u$, $Z_1\simeq-\sigma k$ for a known sign $\sigma$. For example $J=h(h-3)$ and $hy=v^2$ give $A\simeq D_1\simeq0$. Use only the corresponding choices $Y=\sigma U$, $Z=-\sigma K_1$ in (8). Neither sign for $S$ gives an identity, by comparing the three coefficients of the homogeneous quadratic on the left with (7). Allowing both signs independently on $Y,Z$ here would lose this conclusion.

**Elimination and the error.** Use $l$ as indeterminate, put $U=(m+l)/2$, $K_1=(m-l)/2$ and multiply the differences of the two sides of (8) over the two choices of $m$ and all choices of the three roots. In the last opposite-edge case use the prescribed $Y,Z$ and multiply only over $m,S$. This gives a polynomial $\Phi(l)$ of degree at most $32$, since the signs can be removed by differences of squares and every individual factor has growth at most quadratic at infinity. It is nonzero by the preceding checks. Its coefficients have bounded degree and height $O(\log(2BM))$.

At $l=u-k$, the value of this polynomial is $O(E h^{-1/2})$. To see this, perform the same products first with the actual $m=u+k$, $Y_1,Z_1,T$ and all their sign changes. The factor with the given signs is small by (6), with the indicated substitutions in the opposite-edge case. Replacing the squares successively by the right sides in (6), and finally $3m^2$ by $4\lambda-l^2$, changes the result by at most $E h^{-1/2}$ since the degrees are bounded. The leading coefficient of $\Phi$ has modulus at least $E^{-1}$. A nonzero constant is impossible at large $h$. Factoring the polynomial gives the asserted approximation to $u-k$ by a root, which has bounded degree and logarithmic height $O(\log(2BM))$.

## The logarithmic estimate

We use the following consequence of Matveev's [complex logarithmic form bound](https://doi.org/10.1070/IM2000v064n06ABEH000314) with the height of the last logarithm in the denominator of the coefficient parameter. Fix an algebraic $\rho$ of modulus one which is not a root of unity. Let $\alpha\ne0$ have bounded degree and logarithmic height at most $A_0\ge1$. For an integer $s$ with $\rho^s\ne\alpha$,
$$
          -\log|\rho^s-\alpha|
                \ll A_0\log(2+|s|/A_0).                         \tag{9}
$$
All constants are effective, depending on $\rho$ and the degree bound.

For clarity, if the distance is below $1/2$, use
$s\log\rho+2j\log(-1)-\log\alpha$ with principal logarithms, choosing $|j|=O(1+|s|)$ so its magnitude is at most twice the distance. In the independent case use Matveev's theorem with the first two logarithm bounds constant and the last one a sufficiently large constant times $A_0$. The parameter $\max(1,\max_i |b_i|A_i/A_3)$ for the three coefficients $b_i$ is $O(1+|s|/A_0)$. The field degrees are bounded.

In the dependent case $\alpha^v=\rho^u\zeta$ for coprime integers $u,v$ with $v>0$ and a root of unity $\zeta$. Its order is bounded by the degree of $\mathbb Q(\rho,\alpha)$. Also $v$ is bounded. Indeed a Bézout combination gives $\beta=\alpha^i\rho^j$ with $\beta^v=\rho\zeta^i$. Thus $\beta$ has the same degree bound and height $\mathrm h(\rho)/v$. The effective positive lower bound for the height of a non-torsion algebraic number of bounded degree follows by enumerating the integer minimal polynomials of height at most one in the logarithmic Weil height convention. Hence $|u|\ll A_0$. Raise the quotient $\rho^s/\alpha$ to the bounded power $v\operatorname{ord}(\zeta)$. If the result is one, separation of roots of unity suffices. Otherwise the fixed logarithms of $\rho,-1$ give a lower bound of the form $(2+|s|+A_0)^{-C'}$ up to a fixed factor for its distance from one. This implies (9).

## A small norm with a prescribed angle

Use the cubic number
$$
           \beta=(h+w+g)/3\in\mathbb Q(\gamma),\qquad
                  N_{\mathbb Q(\gamma)/\mathbb Q}(\beta)=q_0/27 .
$$
Its two nonreal conjugates are $\beta_1=(h+\omega^2w+\omega g)/3$ and $\beta_2=\overline{\beta_1}$. Put $l=u-k$. We have
$$
           3\sqrt h\,\beta_1
               =\omega^2(T+l/6)+\omega l/3+O(E h^{-1/2}).        \tag{10}
$$
The left side is bounded away from zero by $E^{-1}$, by the norm and $\beta\asymp h$. The preceding approximation to $l$ and $12T^2\simeq4q_0-l^2$ determine a choice of algebraic approximation to $T$ within $E h^{-1/128}$, by factoring a quadratic. Substituting in (10) and dividing by the conjugate therefore gives
$$
           |\beta_1/\beta_2-\xi|\le E h^{-1/128}                 \tag{11}
$$
for a nonzero algebraic $\xi$ of bounded degree and height $O(\log(2BM))$.

Fix a unit $\epsilon>1$ in $\mathbb Q(\gamma)$ of norm one. Its nonreal values $\epsilon_1,\epsilon_2$ have modulus $\epsilon^{-1/2}$. Their ratio $\rho=\epsilon_1/\epsilon_2$ is not torsion, since otherwise a positive power of the unit would have repeated conjugate values, be rational by the prime degree and be a rational unit. Choose $s$ with $\epsilon^s\le h<\epsilon^{s+1}$. Then $\eta=\beta/\epsilon^s$ has logarithmic height $O(\log(2BM))$. Indeed a denominator at most $(2M)^{O(1)}$ makes $\beta$ integral and remains sufficient after division by this unit. The real value of $\eta$ is bounded and its other values have modulus at most $E$ by (10).

Apply (9) with $\alpha=\xi\eta_2/\eta_1$, subscripts denoting conjugates, and $A_0=C_0\log(2BM)$ for a sufficiently large absolute $C_0$. By (11) either $\rho^s=\alpha$, giving $|s|\mathrm h(\rho)\le A_0$, or
$$
                    \log h\ll A_0\log(2+\log h/A_0).
$$
Both alternatives give $\log h\ll\log(2BM)$ effectively.

## Two zero factors on one edge

Suppose $xz=h(h-3)$ and $hx=z^2$. Then $z^3=h^2(h-3)$. On the other edge $yv=h(h+3)$ and $hy=v^2$ give $v^3=h^2(h+3)$. In either case let $P_1/Q_1$ in lowest terms with $Q_1>0$ denote $a^2z/h$ or $b^2v/h$ respectively. Then
$$
           h=\frac{\pm3m Q_1^3}{P_1^3-mQ_1^3},\qquad
                     m=4\ \text{or}\ 9 .
$$
The denominator is nonzero and coprime to $Q_1$, so $1\le |P_1^3-mQ_1^3|\le 3m M$ by (2).

Here are the details that keep the dependence polynomial in $M$. Write $\theta=\sqrt[3]m$ and $\beta=P_1-\theta Q_1$. If $Q_1$ is large compared with a fixed power of $2M$, then $|\beta|\ll M/Q_1^2$ and its nonreal values are $(\theta-\omega^j\theta)Q_1+O(M/Q_1^2)$ for $j=1,2$. Their ratio is within $O(M/Q_1^3)$ of the fixed nonzero quotient of the two leading coefficients. Choose a norm-one unit $\epsilon>1$ of this real cubic field and $s$ with $\epsilon^s\le Q_1^{-2}<\epsilon^{s+1}$. The integer of the field $\beta/\epsilon^s$ has all values $O(M)$, hence height $O(\log(2M))$. The same argument using (9) now gives $\log Q_1\ll\log(2M)$. The formula for $h$ completes the proof. $\square$

## What remains

The [six changing rows](../dec26/six-changing-rows.md#one-rational-candidate) recover at most one candidate in a whole band. The new test excludes it if the reduced denominator of $12ZV/(2n-1)$ is too small. In particular it works whether the primes of $2n-1$ are absorbed by one of $Z,V$ or split between the two. It leaves the case of a large remaining denominator. On the real tube alone the quotient has no small-denominator guarantee. The [checker](check_quotient_phase.py) uses Python 3 with SymPy.
