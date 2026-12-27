# A single congruence with a shared variable

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The separated blocks](layers.md#4-dense-systems-with-a-growing-remainder) · [The bare shift](../../cubic-drift/shift.tex#L13-L38) · [The quadratic equivalence](../../cubic-drift/identity.tex#L1-L33)

The unrestricted shared-variable extension of Corollary 2 of
[Several powers](layers.md) already contains cubic integer unboundedness.
There is a version with just one congruence and only one variable with
more than polynomially many digits in the smaller radix. Its coefficient
is fixed by the size parameter. The key is to recover the quotient of
the congruence from its low digits.

## 1. Two equivalent tests

Give $n$ in unary and put
$$
 K=2^n,\qquad U=2^K,\qquad S=U^K,\qquad T=S^K,\qquad M=S-2 .
$$
Thus $T\equiv U\bmod M$. All variables are nonnegative integers in
individual intervals inside $[0,S-1]$. The cost test is
$$
                    \sum_i \sigma_i x_i y_i<0
                   \qquad(\sigma_i\in\{1,-1\}),                 \tag{1}
$$
on disjoint pairs of variables. Lists of rows, entries and variables
are explicit. The bounds in the reductions use only the singleton
$\{1\}$ and intervals $[0,2^b-1]$ with binary $b$. For the reverse
directions the usual [indexed bounds](../../cubic-drift/identity.tex#L1-L33)
are allowed.

**Theorem 1.** The following two decision problems are each polynomial-time
many-one equivalent to cubic integer unboundedness.

1. Impose (1) and simultaneous homogeneous congruences
   $$
                       (A+TB)x\equiv0\pmod M                   \tag{2}
   $$
   with ordinary short integer matrices on the **same** variable list.
   It suffices to allow rows $v\equiv Tu$, $v\equiv u+u'$ and
   $v\equiv u$ modulo $M$, with repeated variables allowed.
2. Impose (1) and **one** homogeneous congruence
   $$
                   U^a D(U)w+\sum_i F_i(U)x_i\equiv0\pmod M . \tag{3}
   $$
   The $F_i$ are ordinary short polynomials, meaning explicit integer
   coefficients of polynomial bit length and polynomial degree. Only
   $w$ may exceed $U^{n+8}-1$. It has the bound $0\le w<S/(8U^a)$
   and does not occur in (1). The exponent $a$ and the monic polynomial
   $D$ are the following fixed functions of $n$.

Let $\mathcal P$ consist of $1$ and the first $n+1$ primes. Take $L$
to be the least power of two at least $8(n+10)^3$. Put
$$
       D_p(Z)=Z^{Lp}-2^L,\qquad D(Z)=\prod_{p\in\mathcal P}D_p(Z),
       \qquad a=\deg D=L\sum_{p\in\mathcal P}p .                 \tag{4}
$$
Use $n$ sufficiently large that
$$
            8a<K,\qquad
            L\Big(1+\sum_{q\ne p}\max(p,q)\Big)<K
                      \quad(p\in\mathcal P).                   \tag{5}
$$
These inequalities are part of the format in (3). They hold eventually
since the first $n+1$ primes have polynomial size. All these choices are
computable in polynomial time. In particular $L\mid K$.

**Theorem 2.** With the cost test omitted, each format is polynomial-time
many-one equivalent to bounded linear integer feasibility with succinct
coefficients as in [the linear equivalence](../../cubic-drift/flags.tex#L8-L28).
In particular both linear formats are PSPACE-hard.

The theorem numbers refer to these specific families. The proofs below
do not decide the space upper bound or the special case of a single
linear pivot $U-3$.

## 2. Recovering the quotient

Write $D,D_p$ also for the values at $U$, and put $Q=U^a$,
$N=K-a$. The following equivalence holds whenever
$0\le X<D/16$ and $0\le Y<U^{2a}$. For $0\le w<S/(8Q)$,
$$
             Q(Dw+Y)\equiv2X\pmod M
             \quad\Longleftrightarrow\quad
             Dw+Y=U^N X .                                     \tag{6}
$$
Indeed write the congruence as $Q(Dw+Y)=2X+(S-2)c$.
Since $Q\mid S$, this forces $2(c-X)\equiv0\bmod Q$.
Also $0<D<Q$, $QDw<QS/8$ and $QY<U^{3a}<S/16$ by (5).
Since $2X<Q/8$ and $M>3S/4$, we have $-1<c<Q/4$.
Thus $c=X$, proving the forward implication. The reverse follows from
$QU^N=S$. Furthermore, whenever $D\mid U^N X-Y$ and $U^N X\ge Y$,
the quotient $w$ automatically satisfies the bound, since
$w\le U^N X/D<U^N/16$.

This is the point of the factor $U^a$ on the entire left side of (6).
The quotient is determined without asking for the digits of $w$ or
introducing an additional equation.

## 3. Simultaneous multiplications

Set $m=n+8$, $b=m+2$ and
$$
             k_p=L\left\lfloor\frac{N}{Lp}\right\rfloor,\qquad
             r_p=N-pk_p .
$$
In particular $k_1=N$. For each $p$ take $q_p$ pairs of nonnegative
integer linear forms $(u_{pj},v_{pj})$ indexed from zero, with
$$
       bq_p\le Lp/4,\qquad 0\le u_{pj},v_{pj}<U^{m+1}
                         \quad\text{on the entire box}.        \tag{7}
$$
We impose all the relations $v_{pj}=2^{k_p}u_{pj}$ by one instance
of (6). Use the sums
$$
    X_p=\sum_{j<q_p} U^{bj}u_{pj},\qquad
    H_p=\sum_{j<q_p} U^{bj}v_{pj},\qquad
    E_p=\prod_{q\ne p}D_q,\qquad
    X=\sum_p E_p X_p,\qquad Y=\sum_p E_p U^{r_p}H_p .             \tag{8}
$$
Here $X_p,H_p,2^{k_p}X_p<U^{Lp/4}$ since $2^{k_p}\le U$
and each digit after multiplication is below $U^b$. Also
$D_p>U^{Lp}/2$ and $0\le r_p<Lp$. Thus
$X/D\le2(n+2)U^{-3L/4}<1/16$ and
$Y<(n+2)U^{5a/4}<U^{2a}$. Equation (6) applies.

If all the requested products hold, the difference $U^N X-Y$ is a
sum of nonnegative multiples of $D$. Indeed
$$
    U^N-2^{k_p}U^{r_p}
       =U^{r_p}\big((U^{Lp})^{k_p/L}-(2^L)^{k_p/L}\big)
$$
is a nonnegative multiple of $D_p$. This supplies $w$ in (6).

Conversely reduce the equality in (6) modulo $D_p$ to obtain
$$
                 D_p\mid E_p U^{r_p}(2^{k_p}X_p-H_p).
$$
As in the [bare-shift packing](../../cubic-drift/shift.tex#L87-L130),
the factors need not be coprime. The common divisor of $D_p,D_q$
divides $2^{Lq}-2^{Lp}$, by raising $U^{Lp}$ and $U^{Lq}$
to the complementary powers. Also $\gcd(D_p,U^{r_p})\le2^L$
because $U$ is a power of two. Therefore
$$
                  \gcd(D_p,E_p U^{r_p})
           \le 2^{L(1+\sum_{q\ne p}\max(p,q))}<U .
$$
The remaining divisor exceeds $U^{Lp/4}$. Hence
$2^{k_p}X_p=H_p$, and the base-$U^b$ digits give the individual
products. This proves the simultaneous assertion including both
directions for every allowed value of the unknown inputs.

Substituting (8) into the congruence of (6) gives (3) exactly.
For short linear forms all its coefficients are short polynomials.
For example the sum of the absolute coefficients of every product of
a subset of the $D_p(Z)$ is at most $(1+2^L)^{n+2}$.
The displayed shifts of the powers of $U$ have polynomial degree.

## 4. All binary addresses from this one row

Start with the [sparse boxed quadratic problem](../../cubic-drift/identity.tex#L228-L280).
Write its cost as a sum of signed monomials $2^e x_i x_j$, using an
input fixed to one for missing factors. Translate an integer threshold
to strict negativity. We can take every original input $x_i<U$ and
every requested exponent $0\le e<N$ by choosing $n$ at least twice
the description length plus a fixed constant. Increase $n$ if needed
for (5) and to bound the number of requests below by $n$. This padding
costs polynomial time. All auxiliary variables other than $w$ are
given the box $[0,U^m-1]$.

For each signed monomial use fresh outputs for $z=2^e x_i$ and
$z'=2^0 x_j$, then use the signed product $zz'$ in (1). The outputs
are distinct even for repeated inputs or squares. It remains to
construct these requests without any extra equations.

For one exponent use the [small-primes lemma](../../cubic-drift/shift.tex#L40-L60)
with $N$ in place of $K$. For completeness put
$P=\prod_{p\ne1}p>N$, $h=\lfloor eP/N\rfloor$ and take
$0\le c_p<p$ with $c_pP/p\equiv h\bmod p$ for $p\ne1$.
Then
$$
       h/P=c_0+\sum_{p\ne1}c_p/p,\qquad -(n+1)\le c_0\le0 .
$$
The integrality is by the pairwise coprimality of the primes.
Consequently
$$
         e=c_0 N+\sum_{p\ne1}c_p k_p+d,\qquad 0\le d<1+a .      \tag{9}
$$
Indeed $0\le e-Nh/P<1$ and $0\le N/p-k_p<L$.
Thus $2^d$ has ordinary polynomial bit length.

Start one chain at the linear form $2^d x_i$. Request $c_p$
successive multiplications by $2^{k_p}$ for each $p\ne1$, then one
by $2^{k_1}$. Start the other chain at $z$ and request $1-c_0$
multiplications by $2^{k_1}$. Use **the same output variable** for the
last step of the two chains. Their equality says exactly $z=2^e x_i$
by (9). The extra common step covers also $e=0$ and all empty lists of
prime steps. The chain is only a list of the pairs used in (8).

On correct inputs all intermediate values fit the assigned box.
The two starting values are below $U^2$ and each $c_p k_p<N$, so
each chain increases the exponent by at most $(n+2)K$.
For arbitrary assignments every individual form is below $U^{m+1}$.
There are at most $np$ steps of type $p\ne1$ and at most $n(n+3)$
of type $1$. These bounds give (7). This proves the reduction to
(3), with no side equations.

For the linear case first use the [sparse linear formulation](../../cubic-drift/flags.tex#L229-L245),
writing inequalities as equalities by nonnegative slacks with
power-of-two bounds. Request each shifted term by (9). To equate
two nonnegative sums of resulting terms, request one multiplication
by $2^{k_1}$ of each sum with a common output variable. This enforces
equality exactly. Pad $n$ so the number of shift requests plus twice
the number of equations, and the total number of summands, are at
most $n$. Correct sums are below $nU^2$, and on the whole box they
are below $nU^m<U^{m+1}$. Both the correct outputs and the counts
still meet the preceding bounds.

## 5. From one row to the shared blocks

Compute the polynomial expressions of (3) modulo $M$ by additions,
copies and multiplication by $T\equiv U$. Ordinary nonnegative
multipliers use binary doubling and addition. Equate the two sums
after moving all negative terms to the other side. If a zero register
is needed, use $v\equiv v+v$ with $0\le v<M$. Every intermediate
register may be assigned its canonical residue. Conversely all such
computations give the required congruence. The number of operations
is polynomial by the degree and bit bounds in §3. This gives (2).
The new registers can equally have the full interval $[0,S-1]$
since only their residues are used.

The reverse reductions are direct. Replace $T$ by $U$ in (2).
For each congruence introduce a signed quotient multiplying $S-2$,
bounded in absolute value by the sum of the absolute term bounds.
A signed quotient may use the difference of two nonnegative variables.
All coefficients expand into sparse signed binary powers and all
necessary bit-length bounds have polynomial-size addresses.
This gives the succinct linear problem in Theorem 2. For Theorem 1
penalize squared row errors by a power of two larger than the entire
absolute cost bound in (1), then apply the quadratic equivalence.
The resulting strict test succeeds precisely when every equation is
met and (1) holds. This proves both theorems. $\square$

The [separated-block proof](layers.md#4-dense-systems-with-a-growing-remainder)
uses a diagonal scaling of columns. In the present construction a
register can be the unscaled output of one multiplication and the
scaled input of the next. The reduction shows what is at stake in
removing that distinction, even though the only multiplier in (2) is
the same bare shift in every row. In (3) the whole obstruction is
concentrated in the coefficient (4) of one variable. A space algorithm
for this single-row family suffices for unrestricted cubic escape.
