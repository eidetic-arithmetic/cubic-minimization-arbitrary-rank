# A single-exponential rational Subspace Theorem for one real place

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

## 1. The estimate

Let $A$ be an invertible real $n$ by $n$ matrix over a number field of degree $D$ in its given embedding. Suppose the absolute logarithmic heights of the entries are at most $b\ge1$. Write $h(E)$ for the logarithm of the maximum absolute primitive Plücker coordinate of a rational plane $E$. Use sup norms throughout.

**Theorem 1.** Take $n\ge2$, $0<\tau\le1$, $0\ne x\in\mathbb Z^n$, $H=\max(2,\|x\|)$. Suppose
\[
                     \prod_{i=1}^n |(Ax)_i|\le H^{-\tau}.
\]
Then $x$ satisfies a nonzero integral linear equation with coefficient bits at most
\[
               \exp\!\left((n+\tau^{-1}+\log(2D))^{O(1)}\right)b.
\]
The constants are absolute and effective. Zero readings are allowed.

The estimate uses the integer prime vanishing criterion and auxiliary polynomial theorems of Alpöge, Anonymous and Claude (AAC), [project 11 at revision d4095ec](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src). It avoids the degree of a splitting field. Two integers code the chosen real embedding in the vanishing criterion. The reductions at its prime use every root of a single polynomial and one identity in two variables. A second idea handles an **arbitrary** gap in a basis of successive minima. We balance the auxiliary polynomial at the rational coordinate frame as well as the conjugate frames. Triangular elimination then lets us delete a column at the gap while retaining the original ambient dimension. The resulting hyperplane has a specified ratio of maximal minors.

**Consequence for cubic minimization.** Apply Theorem 1 with $\tau=1/4$ in the two product tests of [constantproduct.tex](../../../../../research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/Ramanujan-challenges/breakthrough-secant-real-s2/useful-tools-on-cubic/constantproduct.tex#L68-L151). At current chart dimension $j$ the number of coordinates is at most $j+1$, the common field degree is at most $2^{(j+2)^{O(1)}}$, and $b\le2^{(j+2)^{O(1)}}b_0$ for incoming bit cost $b_0$ by the [geometric field calculation](../../../../../research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/Ramanujan-challenges/breakthrough-secant-real-s2/useful-tools-on-cubic/oneframe.tex#L54-L110) and [normalized slot calculation](../../../../../research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/Ramanujan-challenges/breakthrough-secant-real-s2/useful-tools-on-cubic/placecut.tex#L106-L156). These costs concern the rows, independently of the later tube radius.

The theorem gives the requested bound $D(j)b_0$ with $D(j)=2^{(j+2)^{O(1)}}$. [OpenAI’s Schanuel theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean) provides [logarithmic independence S](../../schanuel/README.md). By the [certificate bound and hardness corollary](../../../../../research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/Ramanujan-challenges/breakthrough-secant-real-s2/useful-tools-on-cubic/threecost.tex#L227-L251) this proves **NEXP-completeness of threshold** and **$\mathsf{EXP}^{\mathsf{NP}}$-completeness of parity of the finite integer minimum**. Value with statuses takes deterministic exponential time with an NP oracle. The rank-dependent time for nondeterministic threshold and for this value algorithm is $2^{(r+2)^C}(L+2)^C$ for recession rank $r$, input length $L$ and an absolute constant $C$. The same corollary gives the $\mathsf{OptEXP}$ characterization on finite instances. These bounds concern decisions and values. They do not bound the length of an actual optimizer.

## 2. Inputs from project 11

We state the needed versions to make the dimensional dependence explicit. For notation see the [digit weights and derivatives](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/WittCoordinatePolynomials/DepRestrictSupport.lean#L25-L78) and the [initial-digit map](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/DerivativeIdealElimination/GrpOver.lean#L18). In this section and below set $K=\overline{\mathbb F}_p$ and work with Witt vectors of length $\ell=m+1$. One Witt indeterminate $z$ has $\ell$ ordinary coordinate variables $z_j$, of degrees $p^{j-m}$, $0\le j\le m$. A weight $w(z)$ on $z$ gives coordinate weight $w(z)p^{j-m}$. Degrees and weights add on monomials. For an ordinary polynomial $f$ over $K$ write $\langle f\rangle=f((z_0^{p^m})_z)$. For a Witt vector $v$, $[v_0]$ denotes the Teichmüller vector. Write $\mathcal D_a$ for the space of coordinate polynomials of degree at most $a$.

We can freely use the first $\ell$ digits of full Witt vectors in these results, since evaluation through digit $m$ only depends on digits through $m$, and Witt matrices over $K$ invertible modulo $p$ lift to invertible matrices of full vectors.

The Witt sum has coordinate weight at most the larger input weight and the Witt product has coordinate weight at most the sum of the input weights, in the convention that coordinate $j$ has the stated bound multiplied by $p^{j-m}$. This follows from weighted homogeneity of addition and separate weighted homogeneity of multiplication with ordinary digit degrees $p^j$. Constants in $W_\ell(K)$ have weight zero. Multiplying a Witt vector by $[v_0]$ multiplies digit $j$ by $v_0^{p^j}$. For a coordinate polynomial $P$, $D_I P$ denotes the coefficient of the monomial of multi-index $I$ in the second argument of $P(z+_W z')$. For homogeneous $P$ these derivatives are zero or homogeneous of degree $\deg P-\deg I$.

### Integer vanishing

Here are the [integer criterion and recursive subspaces](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/SubspaceAuxiliaryPolynomial/RulesDep.lean#L80-L106) and the [uniform estimate, cardConditionArithmetic_2](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/AbcOverRationals/RationalAbcTheorem.lean#L32-L33). Use two stages, one divisor in each. Let $J$ be a positive real scale, and take the following data.

* There are at most $a$ integer variables $z$, assigned integer values $z^*$ with $\log\max(1,|z^*|)\le w(z)J$, and at most $a$ polynomial equations $r_i(z)=0$ true at these values.
* The integer polynomials $r_i$ have degree at most $B$ and coefficient bits at most $b'$. Two designated variables $u_1,u_2$ have positive values. Exponents $g_1,g_2$ are positive integers at most $B$. An integer $M_0\ne0$ has $\log |M_0|\le BJ$.
* Weights are nonnegative and at most $B$. Set $0\le v_i\le g_i\log(u_i^*)/J-1$ for $i=1,2$. Take $B\ge\max(2,a,\ell)$.

Form $\mathcal R$ by taking the span of all monomials in the Witt digits of the $r_i$ with degree between $1$ and $B$, measured **before** substituting those polynomials. In this definition an integer coefficient is sent to the corresponding integer in the Witt ring. Set $\mathcal N_0=0$ and
\[
 \mathcal N_i=\mathcal N_{i-1}+
 \left(\mathcal D_B\cap\{\text{weight}\le v_i\}\cap
  \big((K\langle u_i\rangle^{g_i}+\mathcal R+\mathcal N_{i-1})\mathcal D_B\big)\right).
\]
A product of spaces means the span of products. If
\[
             J\ge (1+b')\exp\!\left((a+\ell+\log(2B))^{O(1)}\right),
             \tag{1}
\]
some prime $p>B$ avoiding $M_0$ makes every element of $\mathcal N_2$ vanish on the Witt vectors of the integers $z^*$.

For the rescaling in (1), use AAC's parameter $k=8B$, scale $8BJ$, weights and $v_i$ divided by $8B$. Then the individual height bounds are at most a quarter of the scale and the margin is at least $1/k$. The enlarged degree cutoffs only increase the recursive spaces. In [UniformCriterionBudget](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/AbcOverRationals/TripleLogb.lean#L20-L41) use $s=2$ and $n=\ell$. The two changes of size there have logarithms polynomial in $a,\ell,\log(2B)$. In [towerConstantsSize](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/TowerConstants/DepthCondition.lean#L5-L15), $\log\mathrm{logSqrtLog}(c,n,E)$ is polynomial in $c,n,\log(2E)$, and [arithmeticInProof_7](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/TowerConstants/AbcStatementTowerCondition.lean#L5-L7) has log polynomial in $n,\log(2m')$ on arguments $(n,m')$. Its exponent uses [$84n+94+\max(n,10,2000)$](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/ResidueGeometry/ResidueBoundAssembly/DisjointUnion.lean#L15). This gives (1) for both the scale and coefficient requirements.

### Auxiliary polynomial and binary extraction

Use [PrimeCharPCondition_106](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/EffectiveSubspaceTheorem/NcardConditionCondition.lean#L27-L38), proved by [hclosureHcount](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/EffectiveSubspaceTheorem/HclosureHcount.lean#L117) with the inputs of [arithmeticAuxHclosureHcount](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/EffectiveSubspaceTheorem/EffectiveSubspace.lean#L12-L15), and [powPosOut](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/EffectiveSubspaceTheorem/PolynomialCarrier.lean#L116). Given $d$ invertible $N$ by $N$ Witt matrices $A_s$, take integers $X\ge16$, $2^l\ge8(d+1)N$, $\ell=2lX^2$, and $T=\ell\theta$, $\theta\ge8N$. There is a nonzero homogeneous coordinate polynomial $\Phi$ in $N$ Witt variables of degree
\[
            \gamma\le N(1+2/X)T .
\]
For every $s$, each monomial in $(D_I\Phi)(A_s^{-1}w)$ has degree in the digits of **each** $w_i$ at least $(1-1/X)T-\deg I$. This is the auxiliary result with the inverse matrices, followed by [the derivative estimate](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/EffectiveSubspaceTheorem/PrimeCharPCondition2.lean#L52-L60).

For $N\ge2$ let $Y$ be an $N$ by $N-1$ matrix of distinct Witt variables, with signed maximal minors $C_i(Y)$ taken as ordinary polynomials. Let $S\ge\gamma$ be an integer, and put
\[
 H_0=(S+2m+4)^{4m+2}+(m+1)S,\qquad H_1=4N(m+1)(H_0+S+1).
\]
Assume $p>H_0$. For **any** two distinct indices $i,j$, there is a nonzero binary homogeneous $h$ over $K$ of degree at most $H_0$ with
\[
  \left\langle h(C_i(Y),C_j(Y))\right\rangle
       \in \operatorname{span}_K
       \{(D_I\Phi)(Yt)\mid t\in W_\ell(K)^{N-1},\ \deg I\le4m+3\}\,\mathcal D_{H_1}.
       \tag{2}
\]
This is AAC's [PrimeCharPCondition_85](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/EffectiveSubspaceTheorem/PrimeCharPCondition3.lean#L40-L60), [monotoneDepFactorial](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/EffectiveSubspaceTheorem/MonotoneDepFactorial.lean#L22), with its submodule equal to the displayed span. The signed minors there are those of the transposed array, with the same deletion convention.

## 3. Controlling a plane at an arbitrary gap

**Lemma 2.** Let $N\ge2$ and let $A$ have the field and height bounds of Theorem 1 in dimension $N$. Take $C\ge1$, $0<\eta,\rho\le1$, real numbers $c_i,\lambda_j$ of absolute value at most $C$, and $1\le k<N$. Assume
\[
 \lambda_1\le\cdots\le\lambda_N,\qquad
 \lambda_{k+1}-\lambda_k\ge\eta,\qquad
 \sum_i c_i+\sum_j\lambda_j\le \eta/8 .
\]
Let $R$ be an invertible integral $N$ by $N$ matrix satisfying
\[
 \|R\|\le e^{CJ},\qquad |(AR)_{ij}|\le e^{(c_i+\lambda_j)J},
 \qquad J\ge b\exp\!\left((N+C+\eta^{-1}+\log(2D/\rho))^{O(1)}\right).
 \tag{3}
\]
Then $h(E)\le\rho J$ for the span $E$ of its first $k$ columns. Here the $\lambda_j$ are logarithmic rates.

**Proof.** Suppose $h(E)>\rho J$. We start with a unimodular change of the rational coordinate rows, leaving all column indices in order.

### Selecting one large ratio

Choose $k$ pivot rows successively so that the first $j$ chosen rows give a nonzero minor on columns $1,\ldots,j$ for every $j\le k$. Use their restrictions to the first $k$ columns as a row basis. The remaining rows on those columns have a matrix of coefficients $Z_0$ in that basis. Some entry has rational logarithmic height at least
\[
                     \frac{h(E)-\log(k!)}{k(N-k)} .
\]
Indeed a chart for $E$ has identity on the pivot rows and $Z_0$ on the rest. The product of all denominators clears the minors, and the maximum of their cleared absolute values is at most $k!$ times the product of the maximum absolute numerator or denominator of each entry.

Choose one additional row $j_0$ giving an invertible leading $(k+1)$-minor. If the row of the large entry already works, keep it. If it fails, adding the row $j_0$ to it works. The original entry is the difference of the corresponding entries for this sum and for $j_0$. Thus one of the two has at least half the original log height minus $\log 2$. Permute this successful row into position $k+1$, leaving the first $k$ pivots in place. Extend the row ordering pivot by pivot through $N$. This change $U$ is a permutation with at most one row addition. Replace $R$ by $UR$, $A$ by $AU^{-1}$. The bound (3) on the product is unchanged. We allow $2C$ in place of $C$ and $O(b)$ in place of $b$ in the proof and keep the same symbols. In particular each leading principal minor of the new $R$ is nonzero.

For the new matrix of variables $R$, let $\Delta_j$ be the determinant on its first $j$ rows and columns, $\Delta_0=1$. Define polynomial columns
\[
    L_j=\Delta_{j-1}R_j-\sum_{h<j} \Delta_{j-1,h}(R_j)R_h ,
\]
where $R_j$ is column $j$ and $\Delta_{j-1,h}(R_j)$ replaces column $h$ in $\Delta_{j-1}$ by the first $j-1$ entries of $R_j$. Then $L_j$ vanishes on rows $i<j$, and its $j$th entry is $\Delta_j$. Delete column $k+1$ from this array to obtain $Y(R)$. These are integral polynomial identities valid over every commutative ring. For $i\le k+1$ the signed maximal minors $C_i(Y(R))$ are the corresponding signed minors on the first $k+1$ rows and $k$ columns of $R$, all multiplied by
\[
                       \prod_{j\le k}\Delta_{j-1}\prod_{j\ge k+2}\Delta_j.
\]
This follows by block triangularity and the triangular column operations on the first $k$ columns.

Consequently the selected large entry is, up to sign, a ratio of two such minors by Cramer's rule. Interchange them if necessary, and take integers
\[
     C_i(Y(R))=g\,a,\qquad C_j(Y(R))=g\,u,\qquad
     u>0,\quad (a,u)=1,\qquad \log u\ge\rho J/(8N^2).
     \tag{4}
\]
The last inequality uses (3) to absorb the additive costs. Take integers $s,t$ with $sa+tu=1$. All five logarithms of $\max(1,|\cdot|)$ are at most $C_0J$, $C_0=100N^3(C+1)$, by the determinant bounds and the Euclidean algorithm.

### Coding the real frame

Take an integral primitive element $\alpha$ for the field generated by the entries, of degree $d\le D$ and monic minimal polynomial $f$. Write
\[
             A=\mathcal A(\alpha,1)/a_0 ,
\]
where $\mathcal A$ has integral homogeneous entries of degree $d$ and $a_0$ is a positive integer. The bits of these polynomials, of $a_0$, of $\operatorname{disc}(f)$ and of $\operatorname{Res}(f,\det\mathcal A(Z,1))$ are bounded by $(ND)^{O(1)}b$. Indeed multiply the entries by a common denominator obtained from leading coefficients of their minimal polynomials. A linear combination with coefficients in $[0,d^2]$ distinguishes every pair of embeddings by avoiding fewer than $d^2$ proper linear equations. The conjugate bounds and the elementary symmetric functions give the assertions about $f$. Use the trace matrix of $1,\alpha,\ldots,\alpha^{d-1}$ and Cramer's rule for the coordinates of the integral entries and homogenize. The two remaining bounds follow by determinants. Both discriminant and resultant are nonzero.

Use integers $X=\lceil 1000 NC/\eta\rceil$, $l=\lceil\log_2(8(d+2)N)\rceil$, $\ell=2l X^2$, $m=\ell-1$, $r_0=4m+3$ and
\[
 \theta=\lceil 1000N(C+1)/\eta\rceil,\quad
 T=\ell\theta,\quad S=2NT,\quad
 M=8(C+1),\quad L=\ell S,\quad G=2dL,\quad
 \beta=1/(100(G+S+1)).
\]
Let $Q=\lceil e^{MJ}\rceil$ and let $P$ be a nearest integer to $\alpha Q$. Write $F$ for the degree $d$ homogenization of $f$. Add variables with values
\[
                          V=\mathcal A(P,Q)R,\qquad Z=F(P,Q).
\]
Use the matrix entries of $R$, the five integers of (4) and its Bézout equation, and $P,Q,V,Z$ as the full variable list. Impose the equations in (4) for both minors as polynomials in $R$, $sa+tu=1$, and the defining equations for $V,Z$. Put the following weights on the variables.
\[
\begin{array}{c|c}
 \text{variable}&w\\ \hline
 R_{ij}&C\\
 g,a,u,s,t&C_0\\
 P,Q&M+\beta\\
 V_{ij}&dM+c_i+\lambda_j+\beta\\
 Z&(d-1)M+\beta
\end{array}
\tag{5}
\]
These bounds hold with scale $J$. In fact the log of $Q$ differs from $MJ$ by at most one. Evaluation at $P/Q$ changes each entry of $\mathcal A(\alpha,1)$ and the zero $f(\alpha)$ by at most $\exp((ND)^{O(1)}b)/Q$. Thus the error for $V$ costs at most $(d-1)MJ+CJ+(ND)^{O(1)}b$, below the main bound. All fixed log costs including the rounding errors multiplied by $d$ fit within $\beta J$ by (3). For the excluded-prime integer take
\[
           M_0=Qgu\,\operatorname{disc}(f)
                        \operatorname{Res}(f,\det\mathcal A(Z,1)),
\]
where $Z$ in the resultant denotes a formal argument.

### The first vanishing step

Stage one uses divisor $Q$, exponent $G$ and weight cutoff $GM-1$. Take any prime $p$ avoiding $M_0$ and sufficiently large as specified below. By Hensel lifting, $f$ splits over $W_\ell(K)$ with roots $\alpha_s$ distinct modulo $p$. The matrices $A_s=\mathcal A(\alpha_s,1)$ are invertible by the resultant. Apply the auxiliary theorem with these $d$ matrices **and the identity**. Fix $I$ with $\deg I\le r_0$ and write $\Psi=D_I\Phi$. We can ignore zero derivatives.

In any monomial of $\Psi(A_s^{-1}w)$, or of $\Psi(w)$ itself, write $e_i$ for the degree in $w_i$. Thus $\sum e_i=\gamma_I=\gamma-\deg I$ and $e_i\ge(1-1/X)T-r_0$. For any $|\mu_i|\le C$ this gives
\[
      \sum_i\mu_i e_i\le T\sum_i\mu_i+CN(4T/X+2r_0)
                            \le T\sum_i\mu_i+\eta T/16 .
      \tag{6}
\]
Indeed the sum of the negative deviations from $T$ in absolute value is at most $N(T/X+r_0)$ and the total signed deviation is at most $2NT/X$.

Let $z$ be a vector of $N$ free Witt indeterminates. Only for extraction of coefficients write
\[
                     \Psi(Rz)=\sum_\nu F_\nu z^\nu ,
\]
where $z^\nu$ ranges over ordinary monomials of the digits. Let $\lambda(\nu)$ be the sum of their separate normalized degrees multiplied by $\lambda_j$. We claim
\[
 \langle Q\rangle^G F_\nu\in\mathcal N_1+\mathcal R\mathcal D_{B/8}
 \quad\text{if}\quad
 \lambda(\nu)\le T\left(\sum_j\lambda_j-\eta/2\right).
 \tag{7}
\]
No $z$ is added to the numerical input of the integer criterion. The proof uses temporary weights $-\lambda_j$ on the formal $z_j$, which may have either sign.

Fix $s$. Write
\[
 E_s=P-\alpha_s Q,\quad B_s=\prod_{v\ne s}(P-\alpha_v Q),\quad
 U_s=Q^d B_s,\qquad
 \mathcal A(P,Q)=Q^d A_s+E_s\mathcal B_s(P,Q).
\]
Here $\mathcal B_s$ has homogeneous entries of degree $d-1$. With the Witt equation vectors $R_V=\mathcal A(P,Q)R-V$ and $R_Z=F(P,Q)-Z$ we have
\[
              U_s A_sR=B_s(V+R_V)-(Z+R_Z)\mathcal B_s R.
              \tag{8}
\]
For a Witt vector $U$ put
\[
        I(U)=\sum_{j=0}^{\ell-1}(-1)^j[U_0]^{\ell-1-j}(U-[U_0])^j.
\]
Then $I(U)U=[U_0]^\ell$, since the kernel of projection onto the initial digit has $\ell$th power zero. This identity holds over the polynomial ring in characteristic $p$.

Multiply (8) by $I(U_s)$ and on the right by $z$. Substitute the result for $w$ in $\Psi(A_s^{-1}w)$. By homogeneity the output equals
\[
                 U_{s,0}^{\ell\gamma_I p^m}\Psi(Rz).
                 \tag{9}
\]
The exponent is integral. In this expansion first regard $R_V,R_Z$ as new Witt variables. Assign them the respective weights of $V,Z$. Put $w_U=(2d-1)(M+\beta)$. The right side of (8) after both multiplications has row weight at most $\ell w_U+c_i$. For the first term use $(d-1)(M+\beta)+dM+c_i+\lambda_j+\beta-\lambda_j\le w_U+c_i$. For the second use $(d-1)M+\beta+(d-1)(M+\beta)+C-\lambda_j\le w_U+c_i$, by $M\ge3C$. The factor $I(U_s)$ contributes at most $(\ell-1)w_U$.

Take the coefficient of $z^\nu$ in (9). Removing this monomial adds $\lambda(\nu)$ to the weight bound. By (6), the assumption in (7) and the combined sum bound of Lemma 2, the coefficient terms have weight at most
\[
    \ell\gamma_I w_U+T\sum_i c_i+\eta T/16+\lambda(\nu)
                 \le \ell\gamma_I w_U-\eta T/4.
\]
Separate monomials whose total degree in the equation variables is at least one. Upon substitution they lie in $\mathcal R$ times bounded-degree polynomials. In the others substitution increases the weight by at most $M+3C+1$. Indeed the actual weight of $(R_V)_{ij}$ is at most the larger of its assigned weight and $d(M+\beta)+C$. Its excess is at most $3C+d\beta$. For $R_Z$ the bound is $d(M+\beta)$, with excess at most $M+d\beta$. This treatment of the terms below degree one is necessary because an initial digit has degree $p^{-m}$.

Multiply the resulting coefficient identity by $U_{s,0}^{(L-\ell\gamma_I)p^m}$. To combine the identities use the ordinary binary identity over $K$
\[
             Q_0^G=\sum_s H_s(P_0,Q_0) U_{s,0}^{L},
             \qquad \deg H_s=G-(2d-1)L.
             \tag{10}
\]
Indeed the polynomials $\prod_{v\ne s}(x-\overline{\alpha}_v)^L$ times their inverses modulo $(x-\overline{\alpha}_s)^L$, represented by polynomials of degree less than $L$, sum to one by degree and the Chinese remainder theorem. Homogenize to degree $dL$ and multiply by $Q_0^{dL}$. Taking the $p^m$th power in (10) yields the required multipliers. Apart from the separated equation terms the resulting polynomial $R'$ has weight at most
\[
                G(M+\beta)-\eta T/4+M+3C+1\le GM-1.
\]
The difference $\langle Q\rangle^G F_\nu-R'$ is a sum of the separated equation terms. Thus $R'$ itself lies in $(K\langle Q\rangle^G+\mathcal R)\mathcal D_B$, so $R'\in\mathcal N_1$ and (7) follows.

For degree bookkeeping, with unit weights on all underlying variables the factors $U_s,I(U_s)$ have respective degrees at most $2d-1,(\ell-1)(2d-1)$. The right side of (8) before or after substitution has degree at most $2d$. Multiplication by $z$ adds at most one. Thus the total degrees through (10), including the ordinary multipliers of the equation monomials, are bounded by $10(G+S+1)$. This also bounds the equation degrees measured before substitution, by treating the equation variables as independent. Every occurrence of degree here is normalized, including when $p$ varies.

### Deleting the gap column

Use a free Witt variable $y_j$ for each $j\ne k+1$, with temporary weight $\lambda_j$. In the identity $\Psi(Y(R)y)=\Psi(Rz(y))$ take $z(y)$ to be the combination prescribed by the formulas for $L_j$. The coefficients in $R$ have temporary weight zero for this argument. Every input $z_i(y)$ is a combination of $y_j$ with $j\ge i$. In particular every monomial in its digit of index $h$ has weight **at least** $\lambda_i p^{h-m}$. This follows by the same homogeneity as for upper bounds, or by negating the weights. The substituted monomial $z(y)^\nu$ therefore has all weights at least $\lambda(\nu)$.

On the other side $(Y(R)y)_i$ only involves $y_j$ with $j\le i$, $j\ne k+1$. Its digit weights are bounded above using
\[
              \mu_i=\lambda_i\quad(i\ne k+1),\qquad
              \mu_{k+1}=\lambda_k .
\]
By (6) in the identity frame every monomial of $\Psi(Y(R)y)$ thus has weight at most
\[
           T\sum_i\mu_i+\eta T/16
                      \le T\left(\sum_j\lambda_j-15\eta/16\right).
\]
Project the polynomial identity onto the terms in $y$ of weight at most $T(\sum_j\lambda_j-\eta/2)$. The left side is unchanged, while on the right only indices satisfying (7) can contribute. This projection takes place **after** substitution and allows arbitrary cancellations. Here $z^\nu$ has degree $\gamma_I\le S$ whenever $F_\nu\ne0$, by separate homogeneity in $z$. Each coefficient of the substituted monomial thus has degree in the $R$ digits at most $NS$ by the degree of the column operations. Specializing $y$ to any vector of Witt constants gives
\[
    \langle Q\rangle^G\Psi(Y(R)y)
         \in(\mathcal N_1+\mathcal R)\mathcal D_{B/4}.
\]
In particular no stability of the vanishing spaces under substitution is required. We multiplied the elements supplied by (7) by bounded-degree polynomials and took sums.

Apply (2) first to a matrix of independent variables and then substitute the Witt polynomials $Y(R)$ in that identity. The multiplier degree $H_1$ grows to at most $NH_1$. Ordinary brackets of the minors specialize to ordinary brackets of the corresponding composed polynomials because the initial digit is a ring map and the substituted polynomials have integral coefficients. For the pair in (4) we obtain
\[
    \langle Q\rangle^G\left\langle h(C_i(Y(R)),C_j(Y(R)))\right\rangle
         \in(\mathcal N_1+\mathcal R)\mathcal D_{B/3}.
\]

### The second vanishing step

Since the initial digit of a Witt equation raised to $p^m$ belongs to $\mathcal R$, we can also substitute the two equations for the minors in ordinary brackets. Put $W=\langle Q\rangle^G\langle g\rangle^{H_0}$. By homogeneity of $h$, padding with the needed power of $\langle g\rangle$ gives
\[
                  W\langle h(a,u)\rangle
                      \in (\mathcal N_1+\mathcal R)\mathcal D_{B/2}.
                  \tag{11}
\]
The multiplier degree here is bounded by $50(G+NS+NH_1+N^2H_0+1)$, since replacing each factor of an ordinary product uses its own equation once and leaves the other factors of degree at most $N^2+1$ each.

Let
\[
    E_2=G(M+1)+2H_0C_0,\qquad
    R_2=H_0+\left\lceil 8N^2(E_2+2)/\rho\right\rceil.
\]
Use $u$ as the second divisor, with exponent $R_2$ and weight cutoff $E_2$. This has the required margin by (4). Write $h(a,u)=u^v h_*(a,u)$ where $h_*(1,0)\ne0$, $v\le H_0$. In $K[a,u,s,t]$ we have
\[
                   u^v\in(h(a,u),u^{R_2},sa+tu-1).
\]
To see this put $e=\deg h_*$, $B_* =s^e h_*/h_*(1,0)$. Then $1-B_*$ belongs to $(u,sa+tu-1)$ by the difference of powers identity. Expand
\[
       1=B_*\sum_{j=0}^{R_2-1}(1-B_*)^j+(1-B_*)^{R_2}
\]
and multiply by $u^v$. The multipliers have degrees at most $10(R_2+1)(H_0+1)$. Applying ordinary brackets and (11) gives
\[
             W\langle u\rangle^v
                 \in (K\langle u\rangle^{R_2}+\mathcal R+\mathcal N_1)\mathcal D_B .
\]
Its weight is at most $E_2$ and its degree at most $G+2H_0$, so it belongs to $\mathcal N_2$. It is nonzero at the given integers modulo every prime avoiding $M_0$. This contradicts the integer criterion.

For clarity, one may take $a_{\rm count}=10(N+1)^2$ for the count bound and
\[
 B=\left\lceil 1000\,(N+C_0+M+d+\ell+S+G+H_0+H_1+R_2+10)^6\right\rceil
\]
for the common cutoff. The composed determinant equations have degree at most $N^2+1$ and all coefficient bits are at most $(ND)^{O(1)}b$. The displayed cutoff bounds $\log |M_0|/J$ by (3) and (5), exceeds $H_0$ and leaves room for all products of multipliers used above. The quantities $\ell$ and $\log B$ are polynomial in $N,C,\eta^{-1},\log(2D/\rho)$. Therefore (3) gives (1) and the necessary prime. This proves Lemma 2.

## 4. From a small relative height to an integral equation

Set $J=\log H$. We may assume $J$ exceeds the bound in Theorem 1 with a suitably increased absolute exponent, since a pair of coordinates supplies an integral perpendicular row otherwise.

Write $w_i=\max(-3nJ,\log|(Ax)_i|)$ with $\log0=-\infty$. Then $w_i\le2J$, $\sum w_i\le-\tau J$. If truncation occurs, a single truncated reading suffices for this inequality. Use
\[
                            B'=\operatorname{diag}(e^{-w_i})A
\]
and let $\lambda_1\le\cdots\le\lambda_n$ be the successive minima of $\|B'z\|$ on $\mathbb Z^n$. Choose independent attaining vectors. The first minimum is at most one. Minkowski's second theorem gives
\[
   \sum_{i=1}^n\log\lambda_i=\log|\det A|-\sum_i w_i+O(n\log(2n)),
   \qquad \log|\det A|=O((nD)^{O(1)}b).
   \tag{12}
\]
Both $A$ and $A^{-1}$ have log norm bounded by $(nD)^{O(1)}b$ by heights and minors. Thus all $|\log\lambda_i|\le (4n+2)J$, by testing the standard basis and bounding the first minimum from below. For some $1\le k<n$,
\[
                      g_0=\log(\lambda_{k+1}/\lambda_k)
                                  \ge \tau J/(2n^2).
\]
Choose such a gap with $\lambda_{k+1}>1$. It exists by summing the increments of $\max(0,\log\lambda_i)$ in (12). The rational span $E$ of the first $k$ attaining vectors contains $x$, since $\|B'x\|\le1<\lambda_{k+1}$.

Let $X$ be the matrix of attaining vectors. Apply Lemma 2 with $N=n$, $R=X$, rates $c_i=w_i/J$ and $\log(\lambda_j)/J$ as its column rates. Use
\[
      C=20(n+1),\qquad \eta=\tau/(2n^2),\qquad
      \rho=\tau/(100n^2D).
\]
The entry bounds on $AX$ follow from attainment and those on $X$ follow using $A^{-1}$. Equation (12) gives the combined sum bound, since $\log|\det A|+O(n\log(2n))\le\eta J/8$. The threshold in (3) fits within Theorem 1. Thus
\[
                                  h(E)\le \rho J.
                                  \tag{13}
\]

Write $\xi$ for the primitive Plücker vector of $E$. Put $N'=\binom nk$ and $T=\bigwedge^k A$. Consider the rational linear space
\[
   U=\{z\in\mathbb Q^{\binom nk}\mid (Tz)_I=0
                              \text{ whenever }(T\xi)_I=0\}.
\]
It has a rational basis with integral coordinates of log norm at most $(N'Dn)^{O(1)}b$ by expansion in a power basis as in Lemma 2 and rational minors. This estimate uses the degree $D$ of the generating field. If $\dim U\ge2$, take a basis element $z$ independent of $\xi$. For every nonzero coordinate of $T\xi$ we have
\[
                  \log|(T\xi)_I|\ge-D h(E)-(N'Dn)^{O(1)}b .
\]
This follows from the product formula for a linear combination with integer coefficients of norm at most $\exp h(E)$. Thus
\[
  \|(\bigwedge^k B')z\|
       \le e^{D\rho J+(N'Dn)^{O(1)}b}\|(\bigwedge^k B')\xi\|
       \le e^{D\rho J+(N'Dn)^{O(1)}b}\lambda_1\cdots\lambda_k.
\]
For the last inequality divide the wedge of the first $k$ columns by its integral content and expand the minors using attainment.

Conversely $B'X\operatorname{diag}(\lambda_j^{-1})$ and its inverse have norms at most $e^{n^{O(1)}}$ by (12), attainment and $|\det X|\ge1$. Also $|\det X|\le e^{n^{O(1)}}$. A coordinate of $(\bigwedge^k X^{-1})z$ other than $\{1,\ldots,k\}$ is nonzero by independence, and has absolute value at least $|\det X|^{-k}$. Therefore
\[
           \|(\bigwedge^k B')z\|
                   \ge e^{g_0-n^{O(1)}}\lambda_1\cdots\lambda_k.
\]
These estimates contradict the gap bound. Thus $U$ is a line and its short rational basis gives $h(E)\le (N'Dn)^{O(1)}b$. A nonzero integral row through $E$ follows by contracting its primitive wedge with a suitable coordinate $(k+1)$-form. This proves Theorem 1.

The dimension $N'$ in this last argument enters only through fixed polynomial powers. The arithmetic estimate was applied solely in dimension $n$.

## 5. Replay and scope

[The proof map](../HANDOFF-2026-12-26.md#how-the-upper-and-lower-bounds-meet) identifies the hypotheses used at each cubic application. Run `leancap-run python3 -B check_sharp.py` here with python-flint for [exact tests](check_sharp.py) of the deleted minors, the truncated inverse, binary interpolation and projection after triangular substitution. In the last test the two-digit Witt variables are formal over a polynomial ring of characteristic two. The identity and the need for the projection can be tested there independently of the large prime required for the arithmetic estimate.
