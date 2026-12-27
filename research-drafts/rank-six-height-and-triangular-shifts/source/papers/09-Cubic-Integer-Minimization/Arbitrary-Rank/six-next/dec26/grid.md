# How high can a shifted ray return on a variable grid?

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The uniform upper bound](../general/diagonal.md#5-the-moving-denominator-and-width) · [The shifted triangle](../general/triangle.md#1-what-persists-at-rank-six)

At the cubic width in six independent coordinates, the largest height on grids of denominator $M$ to $2M$ has scale
$$
 \begin{cases}
   M^{14/3} B^{10/3} & \text{if the line contains no rational point},\\
   M^4 B^{10/3} & \text{if it contains one}.
 \end{cases}
$$
The meaning of scale is a factor $(MB)^{o(1)}$, effective with any specified power loss. Both answers hold **in every open patch of the rescaled errors**, with the denominator in lowest terms. For the fixed $2,3$ example we can prescribe a shrinking interval of objective values near $1/4$. The proof uses the [effective linear exceptions](../general/diagonal.md#1-a-uniform-statement-for-arbitrary-scales) from OpenAI's Theorem A. Classical Schmidt suffices for the asymptotics without effectivity. Neither version of the lower bound supplies the missing classical cutoff for one fixed grid.

## 1. The scale in every dimension

Let $n\ge2$ and let $p=(1,p_1,\dots,p_{n-1})$ have real algebraic coordinates independent over $\mathbb Q$. Fix a real algebraic shift $a$ with $a_0=0$, and a rational $\beta>1/(n-1)$. Put $e_j=(j-1)\beta-1$ and $e=e_n$. For $M\ge1$ integral and $B\ge1$ real let $U=MB$ and
$$
      S_0=M^{(n+1)/e} B^{(n-1)/e}.
$$
For rational rows $r\in\mathbb Q^n$ consider
$$
   W_\lambda=\{r:r\cdot(a-\lambda p)\in\mathbb Q\}.
$$
If there exists a $\lambda$ with $d=\dim W_\lambda>(n+1)/2$ and $e_d>0$, put
$$
   S=\min\{S_0,M^{d/e_d}B^{(d-1)/e_d}\}.
$$
Otherwise put $S=S_0$. Such a $\lambda$ is unique and computable when it exists.

**Theorem 1.** For each rational $\delta>0$ all
$$
 x\in m^{-1}\mathbb Z^n,\quad M\le m\le 2M,\quad T=x_0\ge2,
 \qquad \|x-Tp-a\|_\infty\le B T^{-\beta}
$$
have $T\ll_\delta SU^\delta$. For every sufficiently small fixed $\delta>0$ and all sufficiently large $U$, there are such points with $T\asymp SU^{-\delta}$ in every prescribed nonempty open subset of $(-1,1)^{n-1}$ for the coordinates $T^\beta(x_i-p_i T-a_i)/B$, $i>0$. The denominator can be required to equal $m$ in lowest terms. All constants are effective for fixed input data and a rational box inside the open subset.

**More precisely**, for $0<\delta<1$ let $U^\delta\le L\le SU^{-\delta}$ and let $\Omega$ be a box in a fixed bounded region of $\mathbb R^n$. Count pairs $(m,x)$ with $M\le m\le2M$, $m$ the least positive denominator of $x$, and
$$
       \left(\frac{x_0}{L},\ \left(\frac{x_i-p_i x_0-a_i}{B L^{-\beta}}\right)_{i>0}\right)
             \in\Omega.
$$
Uniformly in the box and in $L$, for some computable $c>0$ the count is
$$
 B^{n-1} L^{-e}\left[
       \operatorname{vol}(\Omega)\sum_{M\le m\le2M} J_n(m)
         + O\big(M^{n+1}U^{-c}\big)\right],
 \qquad J_n(m)=m^n\prod_{\ell\mid m,\ \ell\ {\rm prime}}(1-\ell^{-n}).       \tag{1}
$$
For instance use $L=SU^{-\delta}$ and a box around $(1,z)$ with $z$ in the open subset. Since $J_n(m)\ge m^n/\zeta(n)$ the main term dominates. Taking $\delta$ small ensures $L\ge U^\delta$ because $S$ is the minimum of monomials with positive exponents.

### Finding the projection and proving the upper bound

Use $K=\mathbb Q(p,a)$. If $W_\lambda\ne0$ then $\lambda\in K$ by independence. The graph
$$
   \{(r,k)\in\mathbb Q^{n+1}: k+r\cdot a=\lambda(r\cdot p)\}
$$
has the same dimension and two distinct graphs have zero intersection. This proves uniqueness in the indicated range.

In a rational basis of $K$ form the matrix of
$$
    A_\lambda:(r,k)\mapsto k+r\cdot a-\lambda(r\cdot p)
$$
in the unknown rational coordinates of $\lambda$. For each possible rank $s<(n+1)/2$, use the equations from all minors of size $s+1$ on the open set of rank at least $s$. At a rational solution the tangent space is zero. Indeed a rational tangent $v\in K$ must satisfy
$$
          v\{r\cdot p:(r,k)\in\ker A_\lambda\}
                      \subseteq\operatorname{im}A_\lambda .
$$
This follows by differentiating the minors in bases putting the matrix in rank normal form. The space inside braces has dimension $n+1-s>s$ and multiplication by a nonzero $v$ is invertible. The tangent equations are rational, so triviality over $\mathbb Q$ gives geometric triviality. Compute the zero-dimensional locus where the Jacobian has full column rank by elimination and retain the rational solutions of the specified rank. This avoids a rational-point test on arbitrary components.

The [moving-grid upper bound](../general/diagonal.md#5-the-moving-denominator-and-width) gives $T\ll_\delta S_0 U^\delta$. For a basis matrix $R$ of the large $W_\lambda$ we also have
$$
    Rx-R(a-\lambda p)=(T+\lambda)Rp+O(BT^{-\beta}).
$$
The left side has denominator dividing a fixed multiple of $m$, and the coordinates of $Rp$ are independent. When $BT^{-\beta}$ is at least a sufficiently small fixed multiple of $T$, the claimed bound follows from $T\ll B^{1/(1+\beta)}$. Otherwise take $T$ large. On clearing denominators one coordinate has size $\asymp mT$ and $d-1$ independent differences from its prescribed multiples have size $O(mBT^{-\beta})$. The product is $O(m^d B^{d-1} T^{-e_d})$. The [linear exceptions theorem](../general/diagonal.md#1-a-uniform-statement-for-arbitrary-scales) bounds $T$ by the second scale times $U^\delta$ off finitely many proper rational subspaces, by taking a sufficiently small tolerance. On each exceptional subspace a rational normal does not annihilate $Rp$, so $T\ll 1+BT^{-\beta}$. This proves the upper bound.

## 2. Why just one projection suffices

Put
$$
      H=ML,\qquad E=MBL^{-\beta},\qquad V=M H E^{n-1}.
$$
Write $h=mx_0$, $y_i=mx_i$ for $i>0$. In counting (1) the relevant lattice is the image of $\mathbb Z^{n+1}$ by
$$
       (m,h,y)\longmapsto
          (m/M,\ h/H,\ ((y_i-p_i h-a_i m)/E)_{i>0}).
$$
It has covolume $1/V$. The dual vectors have coordinates
$$
         M(k+r\cdot a),\quad H(r\cdot p),\quad (E r_i)_{i>0},
                \qquad (r,k)\in\mathbb Z^n\times\mathbb Z.        \tag{2}
$$

**Lemma 2.** For some effective $b>0$ every nonzero dual vector has length $\gg\min(M,U^b)$. If instead $m$ is fixed and the first coordinate and the $a_i m$ terms are dropped, every nonzero dual vector of this $n$-dimensional lattice has length $\gg U^{\min(\delta,\delta e)/(2n)}$ whenever $M\le U^{\delta e/4}$.

**Proof.** The following argument uses the product form of the linear exceptions theorem, through dimension $n$ for the input from OpenAI. Suppose first $r\ne0$. In any fixed rational subspace of dimension $j$ containing such a vector keep $r\cdot p$ and, if independent on the subspace, $k+r\cdot a$. Complete to independent forms from the $r_i$, $i>0$. This is possible by invertibility of (2). With both readings kept the product of the scales is
$$
           H M E^{j-2}\ge\min(HM,V),\qquad
           V=(S_0/L)^e\ge U^{\delta e}.
$$
With just one reading it is $H E^{j-1}$. The subspace then belongs to one of the graphs above, since $r\cdot p$ does not vanish identically. For $e_j\le0$ the product $M^j B^{j-1} L^{-e_j}$ is at least $U$ when $j\ge2$, and $H\ge U^\delta$ when $j=1$. For $e_j>0$ and $j\le(n+1)/2$, inserting $L=S_0$ gives
$$
    M^{((n+1-2j)\beta+n+1-j)/e}B^{(n-j)/e}\ge1.
$$
Thus the actual product is at least $U^{\delta e_j}$. For larger $j$ with $e_j>0$ the graph has dimension $d\ge j$ and the second scale gives $H E^{d-1}\ge U^{\delta e_d}$. Use $H E^{j-1}\ge\min(H,H E^{d-1})$.

All these lower bounds are fixed positive powers of $U$. A vector of length at most $U$ in (2) has ordinary integral coefficients bounded by a fixed power of $U$ by inversion. In an integral basis of the fixed subspace the product of the chosen unscaled forms on the vector is $\gg U^{-\epsilon}$ off finitely many proper rational subspaces, with any fixed $\epsilon>0$. Choose it smaller than half the least of the positive exponents. Multiplication by the scales gives the required power lower bound for the length outside those subspaces. Repeat on each exceptional subspace, strictly decreasing dimension. The only remaining vectors have $r=0$ and length at least $M$.

For fixed $m$ the dual omits the first reading. The corresponding product is at least
$$
         \min(H,H E^{n-1})=\min(H,V/M).
$$
Here $V/M\ge U^{3\delta e/4}$. Since $H\ge U^\delta$, taking $\epsilon<\min(\delta,\delta e)/4$ in the same argument proves the assertion. $\square$

## 3. Prescribing the patch and retaining the exact denominator

Write $N=n+1$. Choose $0<\alpha<\min(\delta,\delta e)/(8n)$. If $M\ge U^\alpha$, the first bound in Lemma 2 and lattice transference give a last successive minimum $\ll 1/R$ for $R=U^\gamma$, with $0<\gamma<\min(b,\alpha)$. For clarity, the products of opposite successive minima of a lattice and its dual are at least one by the integral pairing and dimension. Their product is bounded in terms of the dimension by Minkowski's second theorem applied twice. This gives the stated upper bound.

Count in the bounded polytope
$$
       \mathcal P=\{(s,z):1\le s\le2,\ z/s\in\Omega\}.
$$
The volume is $\operatorname{vol}(\Omega)\int_1^2 s^n\,ds$. Its boundary neighborhood of thickness $t\le1$ has volume $O(t)$ uniformly, by the bounded number of flat faces. A lattice with last minimum $\lambda_N$ has a fundamental cell of diameter $O(\lambda_N)$, by using the nearest-point cell and rounding in the sublattice from independent vectors. For the sublattice of multiples of $q$, $q\le R$, the count is therefore
$$
         \frac{V}{q^N}\big(\operatorname{vol}(\mathcal P)+O(q/R)\big).
$$

Here are details controlling all larger common divisors. Write $\lambda_1\le\cdots\le\lambda_N$ for the minima of the original scaled lattice. The count for multiples of $q$ is
$$
             \ll\prod_{j=1}^N(1+1/(q\lambda_j)).
$$
Indeed choose independent vectors at the successive minima, of determinant comparable with the covolume by Minkowski's second theorem. Their sublattice has bounded index. In each coset the coordinates in this basis for a bounded region have ranges $O(1/\lambda_j)$ by Cramer's rule, and dilation by $q$ divides the ranges by $q$. No divisor above $C/\lambda_1$ contributes since the polytope misses zero. Now $1/\lambda_1$ is bounded by a power of $U$ by inverting the scaling. Summing for $q>R$, the terms of degrees zero and one cost $O(\lambda_1^{-1}\log(2U))$. For degree $j\ge2$ the cost is
$$
        O\left(R^{1-j}\prod_{i\le j}\lambda_i^{-1}\right)
                =O(V R^{1-N})
$$
since $\lambda_i\ll R^{-1}$ and $\prod\lambda_i^{-1}\asymp V$. The first two terms cost $O(V R^{1-N}\log(2U))$ by the same comparison. Möbius inversion now gives
$$
       \frac{V}{\zeta(N)}\operatorname{vol}(\mathcal P)+O(V/R)
$$
for primitive vectors, as $N\ge3$. This is (1), by
$$
     \sum_{M\le m\le2M}J_n(m)
        =\frac{M^{n+1}}{\zeta(n+1)}\int_1^2 s^n\,ds+O(M^n),
$$
obtained by expanding $J_n(m)=\sum_{q\mid m}\mu(q)(m/q)^n$ and summing powers.

When $M<U^\alpha$ fix each $m$ separately. A vector must be primitive together with $m$, so only divisors $q\mid m$ occur. Lemma 2 gives a last minimum $\ll U^{-4\alpha}$ for the $n$-dimensional lattice, of covolume $M/V$. Count its $q$-multiples in $(m/M)\Omega$ after the prescribed translation by the shift. Tiling gives
$$
        \frac{V}{M q^n}\big((m/M)^n\operatorname{vol}(\Omega)
                                   + O(q U^{-4\alpha})\big).
$$
Translations do not change the boundary bound. Since $q\le2U^\alpha$, summing with Möbius signs over $q\mid m$ and then over $m$ gives (1). This completes Theorem 1.

**Congruences.** In the first regime $M\ge U^\alpha$, one can also fix a residue of $(m,h,y)$ modulo $Q$ which is primitive at every prime dividing $Q$. In the above inversion only $(q,Q)=1$ occur and the small-divisor count uses a translate of the multiples of $qQ$. For $q\le R/Q$ its error is $O(V(qQ)^{1-N}/R)$. For $q>R/Q$ the unrestricted tail estimate is $O(V(R/Q)^{1-N}\log(2U))$, using the same expansion. Thus the main term becomes
$$
    \frac{V\operatorname{vol}(\mathcal P)}{Q^N\zeta(N)}
            \prod_{\ell\mid Q,\ \ell\ {\rm prime}}(1-\ell^{-N})^{-1}
$$
with an error $O(V Q^{-N} U^{-c'})$ for some $c'>0$, uniformly even for $Q\le R^{1/(4N)}$. This keeps a prescribed class of primitive numerators together with the actual denominator.

## 4. The cubic threshold at seven coordinates

At $\beta=1/2$, $n\ge4$, the scale $S_0$ is
$$
           M^{2(n+1)/(n-3)} B^{2(n-1)/(n-3)}.
$$
A second scale can only improve it for $4d>3(n+1)$, by comparison of the exponents. For $n\le7$ this requires $d=n$, equivalent to a rational point on the shifted line. For $n=8$ it already allows $d=7$. For example take arbitrary independent algebraic $p$ as above and all shifts zero except $a_7=\sqrt 2$. Then $W_0$ has dimension seven and the line has no rational point. At $B=1$ the height scale is $M^{7/2}$ in place of $M^{18/5}$. The full two-parameter scale is the minimum of $M^{7/2}B^3$ and $M^{18/5}B^{14/5}$.

In the [fixed rank-six example](../general/triangle.md#1-what-persists-at-rank-six), the independent coordinates are $1,a,a^2,b,b^2,ab$ with $a^3=2$, $b^3=3$, and the corresponding shift ratios are $0,-5/6,-2/3,-1/6,-1/3,-1/2$. Rationality would force the first parameter rational and both $a$ and $a^2$ coefficients zero, which is impossible. Thus $S=M^{14/3}B^{10/3}$. For any supercritical value $l>-3/8$, write the transverse expansion with the stationary shift $u$ as
$$
         f(Tp+u+y)=T q(y)+f(u+y),\qquad y_0=0,
$$
with $q$ positive definite. Take $B=1$, fix $z$ with $q(z)=l+3/8$, and put $L=M^{14/3-\delta}$. In (1) use a box of radius $M^{-\kappa}$ about $(1,z)$, with $n\kappa<c$ and $M^{-\kappa}\ge L^{-1/2}$. This is a box count with no prior restriction on the size of $z$. It gives positive orthant points of least denominator $m\in[M,2M]$ with
$$
        T/L=1+O(M^{-\kappa}),\qquad f(x)=l+O(M^{-\kappa}).
$$
Indeed $y=L^{-1/2}(z+O(M^{-\kappa}))$ and $f(u)=-3/8$. By moving the center in the radial direction by a sufficiently large constant times $M^{-\kappa}$, either side of $l$ can be required. This also works with the primitive residue restrictions above, reducing $\kappa$ if needed. In particular at $1/4$ the width of the objective interval can shrink by a power while retaining heights of the indicated size. Exact equality to a prescribed level is a different question. The [finite checks](check_grid.py) test the exponents, the dual pairing and the primitive residue accounting.
