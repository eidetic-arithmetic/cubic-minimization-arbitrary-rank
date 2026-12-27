# Four constant quadratic directions force a recursive image

**Jason Gray and Nick Etz · Eidetic Arithmetic**

27 December 2026 · Research draft with OpenAI Codex assistance in proof and exposition · [Arithmetic checks](check_constant_directions.py)

## Two sharp thresholds

Allow a completely arbitrary base $b\in B$ and $r$ freely variable integers $y$. Consider an integer-valued function
$$
              F(b,y)=Q(y)+\ell_b(y)+c_b                             \tag{1}
$$
where $Q$ is one fixed nonsingular rational quadratic form, $\ell_b$ is linear and coefficients have bounded denominators. The base and its dependence on the coefficients may even be noncomputable. For a polynomial on a lattice it suffices to find $r$ independent integral directions preserving feasibility in both senses and giving this fixed quadratic part on every translate. Partition the feasible points into cosets of their span over $\mathbb Z$.

**Theorem 1.** If $r\ge4$, the integer image of each fixed (1) is recursive. For definite $Q$, the only possible departure from eventual periodicity on the two tails comes from finitely many individual translates of quadratic coset images of rank four. In rank at least five both tails are eventually periodic. For indefinite $Q$ of rank at least four the image agrees with a periodic set outside a finite set.

**Theorem 2.** If $r\ge3$ and $Q$ is positive definite, unboundedness below forces an infinite fibre. In particular if $|F|$ is coercive on a lattice, then $F$ itself is coercive.

**Sharpness.** Already on a single ordinary paraboloid, and simultaneously on its boundary, there are fixed integral cubics with positive definite constant free block and the following properties.

* With three free coordinates the scalar image can have any nontrivial computably enumerable many-one degree.
* With two free coordinates the same is possible with **every fibre finite**, $F$ unbounded below and every nonconstant polynomial lattice path going uphill, for every infinite c.e. set of the specified degree.

Here a nontrivial set means a nonempty proper subset of $\mathbb N$. In the second statement unboundedness below uses infinitude of the coding set. Each example has positive vertical derivative.

The first theorem concerns one image at a time. No procedure can compute membership uniformly from the cubic even with arbitrarily many constant free squares. Append those squares to the [two-squared-coordinate family](One-or-Two-Squares.tex#L47). Its image on each input stays exactly $\mathbb Z$ or $\mathbb Z_{\ge0}$, with the choice c.e.-complete. In particular the many unused last entries in the [rank-two construction](Zero-Cost.tex#L101) impose a real limitation on using that construction for a single scalar image.

## Quadratic cosets and bounded local divisibility

Complete the square and multiply all values by a common positive integer, leaving the image question unchanged up to this scaling. The centres have bounded denominators, so modulo integral translation there are only finitely many. Clear all denominators in the offsets and the norms. This gives a finite union of sets
$$
             S+\mathcal V,\qquad
   \mathcal V=\{Q(x):x\in L+\nu\}\subseteq\mathbb Z,\quad S\subseteq\mathbb Z ,
                                                                        \tag{2}
$$
where $L$ is a full lattice and $Q$ integral on $L+\mathbb Z\nu$. Each offset in $S$ comes from a base and every norm in the indicated coset is available there. We may assume $S$ nonempty.

For rank at least four, the integers represented by $L+\nu$ at **all finite places** are a union of residue classes modulo some $m$. Outside finitely many primes the lattice is unimodular, the translate is trivial and the prime odd. Reduction then contains a hyperbolic plane and every residue has a nonsingular representative, so Hensel lifting gives all local integers. At each remaining prime the compact local image is open. Every nonzero vector is nonsingular for the norm map. If the zero vector belongs to the coset, the coset is the lattice locally. In an isotropic space one can use a nonzero isotropic lattice vector. In an anisotropic space of dimension four every nonzero local scalar $a$ is represented in the space, since $Q\perp\langle-a\rangle$ is isotropic by the local dimension-five theorem. A neighborhood of zero is then represented by the lattice. Indeed the units and the units times the prime form a compact set covered by images of successively enlarged lattices $p^{-j}L_p$ at nonsingular vectors. One $j$ suffices and scaling back by arbitrary powers of $p$ proves the assertion. A compact open subset of $\mathbb Z_p$ is a finite union of residue balls. Apply the Chinese remainder theorem.

Use [Chan and Oh, *Representations of integral quadratic polynomials*, Corollary 4.8 and Theorems 4.9 and 4.10](https://arxiv.org/pdf/1208.6060#page=15) over $\mathbb Q$. For nonzero values, local representation including the real place gives representation by the genus. In the indefinite case of rank at least four this suffices for global representation. For positive definite rank at least five, all sufficiently large positive locally represented integers are represented. Change sign for negative definite forms.

Here is the precise consequence in positive definite rank four. Let $D$ be the finite set of finite primes of anisotropy. **For each fixed bound on the valuations at $D$**, all sufficiently large locally represented positive integers satisfying that bound belong to $\mathcal V$. To see this, Theorem 4.9(2) asks for primitive representation in $L_p+\mathbb Z_p\nu$ at $p\in D$. If $\nu\notin L_p$, every vector of $L_p+\nu$ is already primitive there, since its image generates the nontrivial cyclic quotient by $L_p$. At $p\in D$ with $\nu\in L_p$, choose a local representative of content $p^{j_p}$ in $L_p$. Then $2j_p$ is at most the target valuation by integrality. Replace $L_p$ by $p^{j_p}L_p$ and take the whole of this smaller lattice at that prime. Keep the original coset at all other primes. This specifies a global subcoset by the Chinese remainder theorem, and the local representative is primitive in its new lattice. There are only finitely many subcosets needed for the fixed bounds. Apply Theorem 4.9(2) to each. This proves the consequence.

## Keeping finitely many bad primes apart

In (2) split $S$ by its residue modulo $m$. For each nonempty part there are fixed **compatible** residues of the target $n$, those for which $n-s$ is represented at all finite places for any $s$ in the part. Only those residues can occur. For indefinite forms, a single offset in the part already supplies every compatible integer with at most one exception. Assume $Q$ positive definite henceforth. Use $D=\varnothing$ for rank above four.

If the offsets in this part are unbounded below, take a sequence $s_i\to-\infty$ converging also in $\mathbb Z_p$ to $\alpha_p$ for every $p\in D$, by compactness. For any fixed compatible integer $n$ other than the at most $|D|$ integers equal to some $\alpha_p$, the valuations of $n-s_i$ at $D$ stabilize at finite values. Also $n-s_i\to+\infty$. The preceding consequence proves $n\in S+\mathcal V$. No effective choice of this sequence is needed.

If the part is infinite but bounded below, choose $|D|+1$ distinct offsets there. Choose $k$ large enough that the selected offsets are pairwise distinct modulo $p^k$ for each $p\in D$. For any compatible target, each prime excludes at most one selected offset by the test $p^k\mid n-s$. So there is always a selected offset with all the valuations less than $k$. All sufficiently large compatible targets occur, and the part is bounded below.

A finite part leaves finitely many translates of $\mathcal V$. These are recursive by positive definiteness and finite search, and eventually periodic in rank above four. This proves Theorem 1, since every finite set and every periodic set are recursive. The argument makes no uniform assertion about which parts are infinite, or the exceptional targets. $\square$

## Bounded gaps in a ternary coset

For Theorem 2 leave only three of the free directions, treating the others as part of the base. Use (2). The following argument needs just one arithmetic progression of local values for each ternary coset.

Use [Kane and Kim, *Theta series of ternary quadratic lattice cosets*, pp. 3–4](https://arxiv.org/pdf/2211.03987#page=3). For a positive definite integral ternary coset, all sufficiently large locally represented positive integers of bounded divisibility at the finitely many bad primes are represented, outside finitely many square classes. In the decomposition of its theta series the Eisenstein coefficients on these numbers are $\gg_\epsilon n^{1/2-\epsilon}$, the orthogonal cusp coefficients are $O_\epsilon(n^{3/7+\epsilon})$, and the unary theta contribution is supported on those square classes.

Choose a nonzero vector of the coset once. Its norm is positive. At all bad primes and those not covered by odd unimodular reduction, restrict the integers to a residue ball about this norm small enough that the valuations are fixed and all values represented locally. This uses nonsingularity at that vector. Elsewhere rank three already gives the hyperbolic plane at good primes. We get a progression with the required properties. If there are $h$ exceptional square classes, every block of $h+1$ successive terms of this progression far enough out contains a represented integer. Indeed each exceptional class among the integers lies in $\{a t^2:t\in\mathbb Z\}$ for a positive squarefree $a$. Consecutive such values have gaps tending to infinity.

Thus $\mathcal V$ has bounded gaps at positive infinity. If $F$ is unbounded below, some $S$ in (2) has distinct members tending to minus infinity. For each of these sufficiently negative offsets add a norm to land in one fixed bounded interval. Some value occurs infinitely often, at distinct bases. This proves Theorem 2. $\square$

## Keeping a nonrecursive image with three free squares

Use the [rigidity lemma](scalar-image.md#a-rigid-range-for-the-trace-identity) for the signed quadratic circuit built from any computable strictly increasing sequence $N_j$ and the c.e. set $\{N_j:j\in A\}$. As [there](scalar-image.md#coding-with-one-remaining-square), use OpenAI's single-fold theorem to keep the signed fibres finite. Take $M$ to be any power of two larger than the stated coefficient bound. The rigidity proof uses only that lower bound. The oddness condition used for a different conclusion in the scalar theorem is unnecessary here. Put
$$
        F_r=M^2\Big(G+\sum_{i=2}^r u_i^2\Big)+\|r_0\|^2-p_1,          \tag{3}
$$
where $r_0$ denotes the four auxiliary **squared base** coordinates called $r$ in that lemma and the $u_i$ are fresh free coordinates. The constant free block on $U,u_2,\ldots,u_r$ is $M^2 I_r$. The [same corner argument](scalar-image.md#from-one-exact-multiple-to-the-entire-vector) gives all nonnegative values and the following **exact** test for each negative target $-q$.
$$
   q>0,\qquad -q\in\operatorname{im}F_r
   \quad\Longleftrightarrow\quad
           N_j-q=M^2\sum_{i=1}^r s_i^2
            \ \text{for some }j\in A,\ s_i\in\mathbb Z .              \tag{4}
$$
Indeed at a negative value the unperturbed cost satisfies $M^2G\le p_1\le1+\|p\|^2$ and the vector $v$ of the lemma is nonzero. Conversely $s_1$ is the freely chosen difference $U-v^tw$ on a genuine lift.

For $r=3$ take $N_j=2^{E_j}$ with $E_j=2^{j+2}$. For $j>i$ the difference $N_j-N_i$ is a power of four times a number congruent to seven modulo eight. By the three-square theorem it is never a sum of three squares. Thus $i\in A$ exactly when $-N_i$ occurs.

For the converse reduction assume first $A$ infinite. If $M^2\nmid q$, the only possibilities in (4) have $N_j<M^2$, since all the other levels are divisible by $M^2$. Thus $N_j=q$ is required. If $M^2\mid q$, only $N_j\ge q$ matter. Put $e=v_2(q)$. For every $E_j\ge e+3$ with $N_j\ge q$ the difference $N_j-q$ has valuation $e$ and odd part congruent to $-q/2^e$ modulo eight. Dividing by $M^2$ preserves the three-square test. If this test succeeds then every sufficiently late $j$ works, giving an immediate yes. Otherwise only $e\le E_j<e+3$ can contribute, at most one index. Check (4) there by the same test, allowing zero. This gives a many-one reduction to any infinite proper $A$, using fixed members and nonmembers for immediate answers. For finite nonempty $A$ the image is recursive and nontrivial, so the same degree statement holds.

## Keeping finite fibres with two free squares

For $r=2$ construct a different sequence. Set $N_{-1}=0$. After choosing $B=N_{j-1}$ take distinct primes $p_t\equiv3\bmod4$ for $-B\le t\le B$. By the Chinese remainder theorem choose the first integer $N_j>2B+1$ in the progression
$$
                 N_j+t\equiv p_t\pmod{p_t^2}\qquad(-B\le t\le B).
$$
This is a computable choice, taking the primes in increasing order. Every $N_j+t$ in this entire window fails the two-square test at its designated prime, since that prime has valuation one. Hence the negative targets contributed by index $j$ in (4) satisfy
$$
                            N_{j-1}<q\le N_j .
$$
Every target has at most one candidate index. Test two-square representability after the divisibility check, then ask the single question about $A$. Again $-N_j$ occurs exactly for $j\in A$. Growth of the integers needed for this sequence poses no restriction on computable reducibility.

To see finiteness for any fixed strip $|F_2|\le H_0$, follow the [bounded strip proof](scalar-image.md#finiteness-even-at-positive-targets). The extra terms are nonnegative. If $\|v\|$ tends to infinity, so does $1+\|p\|^2$ and the lemma applies eventually. Thus the values in the strip are $M^2(s_1^2+s_2^2)-N_j$. The excluded windows force $N_{j-1}< H_0$ once the lemma applies. This allows only finitely many levels and finitely many signed tuples, a contradiction. Bounded $\|v\|$ bounds all coordinates by (3) and the sum of squares identity. The same polynomial path argument as for one square works because the ratio of successive $N_j$ exceeds two. This proves both sharpness claims. $\square$

The [varying-matrix theorem](moving-directions.md#a-finite-set-of-fibres-gives-the-positive-tail) now covers the positive tail with a bounded fourth determinantal divisor, including all base prices of the padded trace construction. The remaining structural question is whether a **coercive**, bounded-below cubic on one paraboloid can have a nonrecursive fixed scalar image. The three-square obstruction to finite fibres used offsets tending to minus infinity. For general functions (1) bounded-below offsets can already code arbitrary sets, by taking $S=\{2^{2^{j+2}}:j\in A\}$ and three ordinary squares. It remains to force these offsets inside the image of a cubic without extra points filling the selected positive levels.
