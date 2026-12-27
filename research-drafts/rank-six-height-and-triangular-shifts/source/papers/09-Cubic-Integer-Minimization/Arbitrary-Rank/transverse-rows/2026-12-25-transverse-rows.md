# A computable transverse integer-row cover

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

**26 December · [Sharp approximation for a changing set of primes](varying-places.md#the-sharp-cost-of-changing-the-places).** The coefficient on the sum of the log primes is exactly $n(n-1)/2$. If the excess over the bound with coefficient $n(n-1)/2-1$ beats the height errors, the [successive short spaces osculate one curve](varying-places.md#when-every-short-plane-has-to-turn). The [joint gap estimate](observed-planes.md#one-prime-for-the-whole-tuple) allows arbitrary local diagonal scales and uses only the observed plane heights. At infinity it gives the [transverse rows in every rank](varying-places.md#transverse-rows-and-last-heights), including every strict exponent above $1/5$ on the fixed triangle. The input is OpenAI’s joint prime count via logarithmic Jacobians and proof search. [Local checks](check_observed_planes.py) and [84 lattice bases](check_varying_places.py) passed against `d16f276ea`. Next eliminate the joint count or supply a numerical last height.

25–26 December 2026 UTC

[Exact arithmetic implementation](transverse_rows.py) · [Tests](test_transverse_rows.py) · [Existing grid-to-height deduction](../../../../ops/repo-map-2026-12/literature-and-priority/GridTube.lean) · [Earlier product and trace reduction](../../../../ops/repo-map-2026-12/literature-and-priority/dossiers/tube-input.md#what-the-external-theorem-actually-supplies)

## Input and output

Let $d,a$ be tuples of real algebraic numbers, specified in a common rational power basis $1,\alpha,\dots,\alpha^{m-1}$ for a real root $\alpha$ of a monic irreducible $f\in\mathbb Z[T]$. Every finite tuple of real algebraic numbers admits this presentation by the primitive element theorem and scaling a generator to be integral. The root index chooses the real embedding. Rational row reduction in the power basis chooses a maximal independent subtuple of $d$ and projects $a$ and grid inputs to the same indices. Write $r\ge2$ for the projected length, $n=r-1$, and $s=r+1=n+2$. Set $u_i=d_i/d_0$ and $w_i=a_i-u_i a_0$ for $1\le i<r$.

For positive rational $\delta$, the algorithm computes one integer cap $K=2^{2^J}$. The cover consists of the pairs $v\in\mathbb Z^r,b\in\mathbb Z$ with $v\ne0$ and $\max(\|v\|_\infty,|b|)\le K$. For all $z\in\mathbb Z^r$, $h\in\mathbb Z_{>0}$ and real $M\ge\max(\|z\|_\infty,h)$, the condition

$$
 |z_0|\,h\,M^\delta\prod_{i=1}^{r-1}|z_i-u_i z_0-w_i h|\le1
$$

implies some pair in the cover has $v\cdot z=bh$. Every pair is transverse to the ray. The cap depends only on the projected coefficients and saving. The family and its membership test are represented without expanding $K$.

## Integer budgets

For a positive integer $N$, put $L(N)=\lceil\log_2 N\rceil$, computed by the bit length of $N-1$. Put $U=1+\max_{j<m}|f_j|$ for the Cauchy bound on the complex roots of $f$. Use $D_*=m!$ and $R_*=sD_*$ for the upper bounds on the closure degree and the total number of forms.

Take $C_F$ to be the common denominator of the coefficients of the polynomials representing all $u_i,w_i$. Let $B_F\ge1$ be the maximum of the integer ceilings of $\sum_j |c_j|U^j$ over those polynomials. The affine coefficient height of every frame row is at most $H_F=L(C_FB_F)$. Every archimedean local maximum of the row with a leading $1$ is at most $B_F$, and the finite contributions are bounded by those of $C_F^{-1}$ because $C_F$ times the coefficients are integral. The product formula gives the claimed bound since $\log x\le \lceil\log_2 x\rceil$ for $x\ge1$. All conjugates obey the same estimates.

To bound the discriminant of the normal closure $E$, write $D=[E:\mathbb Q]\le D_*$, and list the $m$ roots $\alpha_i$ of $f$. They are integral and generate $E$. For two distinct embeddings of $E$, equality of their values on $\theta=\sum_i c_i\alpha_i$ gives a proper hyperplane in the $c_i$. Choose a grid of side $\binom{D_*}{2}+1$ with entries between 0 and $\binom{D_*}{2}$. Each hyperplane has at most one choice in some coordinate for each choice of all other coordinates. The union of the at most $\binom{D_*}{2}$ bad hyperplanes misses a grid point. The resulting integral $\theta$ has distinct images under the $D$ embeddings and generates $E$. Each image has absolute value at most $m\binom{D_*}{2}U$. The discriminant of its power basis is the product of squares of pairwise differences of its images, and its ratio to the field discriminant is the square of the index of $\mathbb Z[\theta]$ in $\mathcal O_E$. Therefore we may use the logarithmic discriminant bound

$$
H_\Delta=D_*(D_*-1)L\left(2m\binom{D_*}{2}U\right).
$$

This calculation uses only the input polynomial and its degree.

Choose $k=\max(0,\lceil1/\delta\rceil-1)$, so $\eta=1/(k+1)\le\delta$. Let $A$ be the exact integer exponent of $2$ in $\texttt{singleBound}(s,R_*,D_*,k)$. Put

$$
\begin{aligned}
U_T&=1+H_F+H_\Delta,& H_Y&=4^s(s+1)^2(1+H_F),\\
U_Y&=L(D_*)+2(s+1)D_*H_Y,&
J&=\max\bigl(A+L(2U_T),\,L(U_Y)\bigr).
\end{aligned}
$$

The formula for $\texttt{singleBound}$ is nondecreasing in $R,D$, so $2^AU_T$ bounds the height threshold. The two terms in the maximum ensure $K\ge\exp(2^AU_T)$ and $K\ge 2^{U_Y}$. The first follows from $\exp(t)\le 2^{2t}$ for $t\ge0$.

## Cover proof

Let $Z=(z,h)$, $g=\gcd(|Z_i|)\ge1$, $Z'=Z/g$, and $N=\|Z'\|_\infty$. In the fixed embedding of $E$ into $\mathbb C$, use the frame

$$
F_0(X)=X_0,\qquad F_i(X)=X_i-u_iX_0-w_iX_{s-1}\ (1\le i\le s-2),
\qquad F_{s-1}(X)=X_{s-1}.
$$

The frame is independent by ordering the two pivot coordinates first. The unnormalized product $P=\prod_i |F_i(Z')|$ is at most the original product without $M^\delta$, by homogeneity and $g\ge1$. Since $1\le N\le M$, it follows that $PN^\delta\le1$.

For each infinite place $v$, choose a representing embedding $\tau_v:E\hookrightarrow\mathbb C$ and an automorphism $\sigma_v$ such that $\tau_v\circ\sigma_v$ is the fixed embedding. Use the coefficientwise conjugated frame $\sigma_v(F_i)$ at $v$. The common list of these frames uses at most $sD$ entries because each infinite place has multiplicity at least one. Repetitions are allowed. The rational vector $Z'$ is fixed by every automorphism. Each archimedean norm of $Z'$ is $N$, and each finite norm is $1$ by primitivity. Thus the height called $\texttt{affineHeight}$ is $\log N$, and the archimedean normalized product, with empty finite-place test set, is exactly

$$
 (P/N^s)^D\le \exp\bigl(-(s+\eta)D\log N\bigr).
$$

Here the total multiplicity is $D$, with multiplicity two at each complex place.

If the height is at most the threshold, then $N\le K$. Any two-coordinate elimination using a nonzero coordinate of $Z'$ gives a nonzero integral normal with coefficients at most $N$. If the height exceeds the threshold, the numerical Subspace Theorem of Alpöge, Anonymous and Claude gives a nonzero $y$ of absolute projective log height at most $H_Y$ with $y\cdot Z'=0$. [Exact statement](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups/src/Statements/EffectiveSubspace.lean#L49-L75) · [Theorem](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups/src/Statements/EffectiveSubspaceProved.lean#L4-L21)

Choose $y_j\ne0$. Every ratio $x_i=y_i/y_j$ has absolute scalar log height at most $H_Y$ by projecting the height to coordinates $i,j$. For each $i$, a positive integer $c_i\le \exp(DH_Y)$ clears the denominator of $x_i$ in the ring of integers. One choice is the leading coefficient of its primitive integer minimal polynomial, by the Mahler measure formula. Every archimedean image of $x_i$ is at most $\exp(DH_Y)$ in magnitude. Write $C=\prod_i c_i$. The vector $a_i'=\operatorname{Tr}_{E/\mathbb Q}(C x_i)$ is integral, annihilates $Z'$, and has $a_j'=DC\ne0$. Its coefficients are bounded by $D\exp((s+1)DH_Y)\le 2^{U_Y}\le K$. This controls the common denominators after choosing the projective normalization.

Each row $a'$ found above also annihilates $Z$. With $v=(a_i')_{i<r}$ and $b=-a_r'$, the relation is $v\cdot z=bh$. Its first block is nonzero because $h>0$. The projected entries of $d$ are rationally independent, so every row in the box with nonzero first block has nonzero pairing with $d$. This supplies the hypotheses of `GridTube.from_short_rows`.

## Explicit shifted-point cutoff

Let $\beta>0$ and $E_0=\beta n-1>0$. For a rational tolerance $\epsilon>0$, set

$$
\tau=\min\left\{1,\ E_0/2,\ \frac{\epsilon E_0^2}{E_0+n+2+\epsilon E_0},\
        \frac{\epsilon E_0^2}{n+\epsilon E_0}\right\},
\qquad \delta=\frac{1}{\lceil1/\tau\rceil}.
$$

Use this $\delta$ to compile the cover and put $F=E_0-\delta>0$. Then
$p=(n+2+\delta)/F\le(n+2)/E_0+\epsilon$ and $t=n/F\le n/E_0+\epsilon$. The extra $\delta$ in $p$ converts the test from the ray parameter to homogeneous height.

Let $D_0\ge1$ be the same coefficient-based bound on the archimedean magnitudes of $d_i,a_i,u_i$, and let $C_d$ clear the power-basis denominators of the projected $d$. The algebraic integer $C_d v\cdot d$ is nonzero. Its norm in $\mathbb Q(\alpha)$ is a nonzero integer. Each of its $m-1$ other conjugates has magnitude at most $C_d rD_0 K$. Consequently

$$
 |v\cdot d| \ \ge\ \bigl(C_d^m(r D_0 K)^{m-1}\bigr)^{-1}.
$$

This is uniform over the cover. Dividing $(v,b)$ by $v\cdot d$ gives the row data for `GridTube.RowInput`, with both the row norm and shifted constant at most

$$
 A_0=(1+rD_0)C_d^m(rD_0)^{m-1}K^m.
$$

Set $E_K=2L(3D_0)+nL(1+D_0)$ and $V=2(1+rD_0)C_d^m(rD_0)^{m-1}$. Choose $P_0=\max\{m+L(V),\ \lceil E_K/F\rceil\}$ and $C=2^{P_0\,2^J}=K^{P_0}$. Then $C\ge\max\{1,2A_0,((3D_0)^{1+\delta}(1+D_0)^n)^{1/F}\}$. These are the constants in `GridTube.grid_bound`.

In detail, $q\ge1$, $B\ge1$, $h\ge1$ integral, $z=hX$ integral and $\|X-qd-a\|_\infty\le Bq^{-\beta}$ imply $q\le Ch^p B^t$. If $Bq^{-\beta}>q$, use $1/(1+\beta)<t$. Otherwise $M=3D_0 hq$ bounds $h,\|z\|_\infty$, and each middle residual form is bounded by $h(1+D_0)Bq^{-\beta}$. Above $Ch^pB^t$ the small-product test holds. The normalized covering equation gives $q\le A_0+A_0 Bq^{-\beta}$, implying $q\le\max\{2A_0,(2A_0B)^{1/(1+\beta)}\}\le Ch^p B^t$. The projection preserves the residual bound, so the same cutoff applies to the original tuple.

## Exact execution

The following example runs from this directory with SymPy 1.14.

~~~python
from transverse_rows import AlgebraicRay

ray = AlgebraicRay.from_power_basis(
    [-2, 0, 1], 1,
    [[0], [1], [0, 1], [0, 2]],
    [[0], [0], [0], [0]],
)
cover = ray.cover("1/2")
z = ray.project_grid((1000, 2, 3, 900))
assert cover.triggers(z, 1)
assert cover.find_row(z, 1) == ((1, 0), 2)
cutoff = ray.cutoff(2, "1/10")
assert str(cutoff.denominator_exponent) == "31/10"
assert str(cutoff.width_exponent) == "41/40"
~~~

The ascending coefficient vectors encode powers of the chosen root of $T^2-2$. The root index $1$ selects the positive root. The algorithm computes all budgets exactly and tests the real algebraic product at the least admissible $M=\max(h,\|z\|_\infty)$. That test suffices to decide whether any admissible $M$ can trigger. It uses powering modulo $f$ and exact rational root isolation. A two-coordinate relation is checked first on triggering inputs. When it exceeds the cap, the algorithm enumerates the box by max-norm shells until it finds a valid row. The finite family and cutoff are usable symbolically even when full enumeration is infeasible. The high-height branch is certified by the proof. The numerical regressions exercise the input and certificate algorithms at ordinary finite heights.

Run `python3 -B -m unittest -v` for an exact equality at the trigger, the chosen real embedding, projection away from dependent coordinates, rejection of a nonintegral denominator, the normal-closure budgets for $T^3-2$, lazy enumeration and the two cutoff exponents.

## Lean replay

[Bounded trace descent](GridRowTrace.lean) · [Primitive height and weighted product](GridRowSubspace.lean) · [Conjugate frames](GridRowFrames.lean) · [Symbolic row cap](GridRowBudget.lean) · [Finite affine row family](GridRowCover.lean) · [Grid-to-height theorem](GridRowTheorem.lean)

`GridRow.short_of_subspace` proves the rational-grid implication from the exact `EffectiveSubspace.Statement` imported through the arbitrary-rank development. Its primitive height proof extends Mathlib's coprime-integer finite-place calculation to any number field. `GridRow.short_of_normal_subspace` constructs the conjugates using normality and the representing embedding at each infinite place. `GridRow.rowCap_small` and `GridRow.rowCap_large` prove both row-cap inequalities using the integer formulas in this note.

`GridRow.rows_of_subspace` supplies the fixed finite affine integer-row family. `GridRow.dyadic_row_input` feeds it into `GridTube.from_short_rows`, and `GridRow.dyadic_grid_bound` concludes the shifted-point exponent bound. `GridRow.dyadic_row_input_of_house` certifies the affine form height directly from a common denominator and bounds on the archimedean embeddings. The [norm-product lemma](GridRowNorm.lean) gives the numerical lower separation formula used to build the executable cutoff.

Lean takes the normal field, embedding and explicit arithmetic input bounds as supplied data. The reduction from a defining polynomial to a choice of normal field, its degree and discriminant budgets, the real root isolation and coordinate projection, and the numerical choice of the final height constant are given above and in the Python implementation. The Lean cutoff conclusion has the same explicit exponents and an existential positive constant.

Use the shared Lean 4.36.0 and Mathlib cache. The replay used the public companion at [7cf798fa](https://github.com/eidetic-arithmetic/cubic-minimization-arbitrary-rank/tree/7cf798faa209b76d5890e51119883c3f58dd066f). Invoke [the replay script](check-lean.sh) from this directory with that checkout as its argument.

~~~sh
source /workspace/math-env/activate
bash check-lean.sh /path/to/cubic-minimization-arbitrary-rank
python3 -B -m unittest -v
~~~

The replay prints `propext`, `Classical.choice` and `Quot.sound` for the main bridge declarations. The numerical Subspace Theorem is a parameter of the bridge.
