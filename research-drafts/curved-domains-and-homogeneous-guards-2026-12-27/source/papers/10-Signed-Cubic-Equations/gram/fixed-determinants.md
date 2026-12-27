# Individual images of the determinant construction

**Jason Gray and Nick Etz · Eidetic Arithmetic**  
Research draft developed with OpenAI Codex assistance in derivation and exposition.

The [rank-four and rank-five construction](scale-break.md#two-active-coordinates-and-rank-four) gives uniform undecidability at one pair of levels. Here we keep the same two active coordinates and specify the rectangular table precisely. For each fixed instance the joint image is recursive. The proof also locates the failure of uniformity.

## 1. The image

Use the [determinant blocks](scale-break.md#the-determinant-and-its-errors), [integer slots](scale-break.md#the-finite-system) and [cubic (26)](scale-break.md#the-rank-four-cubic) with the direct implementation specified below. Let $n$ be the nonnegative integer input. The outputs are the homogeneous cubic $F$ and the homogeneous quadratic
$$
                    Q=yt-X^2-b^2-E ,
$$
where $E=0$ with the moving report $h_1-ny$ in rank four, and $E=(h_1-ny)^2$ with that report omitted in rank five. We use $h_i$ only for the signed computation slots. Write $(g,h)$ for the target pair.

**Theorem.** For either family the following statements hold.

1. Every level $h<0$ has first-coordinate image $\mathbb Z$.
2. At $h>0$ membership is uniformly decidable. Every attained target has a witness whose absolute coordinates are bounded by an effective polynomial in $1+n+|g|+|h|$ for the fixed circuit.
3. At $h=0$ both tails $|g|>C(1+n)^2$ occur, with polynomial-size witnesses, for an effective constant $C$ depending on the circuit. The negative levels in part 1 also admit polynomial-size witnesses.

Consequently each fixed image belongs to NP for binary targets. For the families built from a complete c.e. set the remaining finite list on the axis cannot in general be determined uniformly in $n$. Indeed $(1,0)$ already encodes membership by the rank-four and rank-five theorem. By the [six-position realization](six-scores.md#two-odd-coefficients-from-six-positions), this gives further examples where uniform membership is complete but every individual image is recursive.

## 2. The implementation

Let $Y=(X,b)^t$, $s=Y^tY$, and let $W$ denote the vector used as the second factor of the rectangular table $Z$. Use $y$ once as its constant slot. Give every passive variable a slot, including each signed computation variable $h_i$, each quotient, each auxiliary multiplication slot, and the independent coordinates introduced by (20) of the source. Include the corresponding linear forms themselves in $W$, so that multiplication of a named form uses its own table column. In particular include
$$
 u_i=y+P\widehat u_i,\quad A_i=P\widehat A_i,\quad B_i=P\widehat B_i,\quad
 v_i=P\widehat v_i,\quad z_i'=P\widehat z_i',\quad w_i'=P\widehat w_i'.
$$
The slots $z_i,w_i$ are unrestricted and occur once each in $W$. No other slot form in $W$ involves them. The table has both rows for every column, with independent integral entries. Do not include $X,b$ in $W$. Write $x_i=g_iX$ as in the source.

Use direct table replacements in (16) and (19) of the source, with the inhomogeneous constants multiplied by $y$ when forming linear reports. Before the table replacements the four expressions in a block are
$$
 z_i'-x_i z_i,\qquad w_i'-x_i w_i,\qquad
 -B_i+2x_i v_i-bA_i-z_i-x_i z_i',\qquad
 A_i-2x_i u_i-bB_i-w_i-x_i w_i'.
$$
For example the last linear report is
$$
           A_i-2g_i Z_{X,u_i}-Z_{b,B_i}-w_i-g_i Z_{X,w_i'} .
$$
For (19) use $A_i-g_iZ_{X,u_i}-4Pp_iT_i(2h_i+y)$. Implement (22) by fresh quotient and intermediate slots using $X,b$ only as multipliers, starting with the computation slots, the quotients or the constant. The signed circuit itself has affine equations in the computation slots, homogenized by $y$. These and the indicated input report complete the linear list $\mathcal L$. In particular no gate or independent affine equation uses a private block variable. Only the displayed last report contains the bare variable $w_i$. There are no $t$ coefficients in the list. The four table entries
$$
                  Z_{X,A_1},\quad Z_{X,B_1},\quad
                  Z_{b,z_1},\quad Z_{b,w_1}                         \tag{1}
$$
are not read by any report. There is at least one block.

Keep the actual correction from (17), with **no** table replacement in this term. Write its homogeneous version as
$$
 J_i^h=y(u_i^2+v_i^2+A_iw_i-B_i z_i)
          +u_i(yw_i'-x_iw_i)-v_i(yz_i'-x_i z_i).
$$
For the prime $P$ and positive even multiplier $K$ in the source the output is
$$
 F=y^3+\frac1P\sum_i(J_i^h-y^3)
       +K\left(t\|W\|^2-2Y^t ZW+y\|Z\|^2+y\|\mathcal L\|^2\right).   \tag{2}
$$
Here the table norm is Frobenius. This is the direct homogeneous form of (26). Including named forms alongside their independent coordinates adds table columns and does not change the exact equations, error estimates or ranks of the guards. All columns must be truthful at the intended level. The proof also works if the hatted columns are omitted while retaining the named forms, since at fixed $y$ bounds on the named forms bound every hatted coordinate.

## 3. All negative levels and both tails

Take $y=1$, $X=b=0$, $h_1=n$ and all other computation variables zero. Set $t=h$ so $Q=h$ in either family. Use all hatted coordinates zero except $\widehat A_1=1$. In particular $u_i=1$ for every block, $A_1=P$, and $B_i=v_i=z_i'=w_i'=0$. Set $w_1=q$ free and all remaining passive variables not yet specified to zero. Start with $Z=0$.

Then $J_1^h=1+Pq$, and every other $J_i^h$ equals one. The only dependence on $q$ in $\|W\|^2$ is $q^2$, and in the linear reports only the last report of block one contributes $(P-q)^2$. Thus (2) becomes
$$
                 F=1+q+K\big((h+1)q^2-2Pq+C_n(h)\big),             \tag{3}
$$
where $C_n(h)$ is an explicitly evaluable integer of absolute size $O((1+|h|)(1+n)^2)$. Varying (1) adds precisely $K$ times the sum of their four squares. There is no mixed term since $Y=0$.

Given $g$, require $q\equiv g-1\pmod K$. For $h\le-1$ the right side of (3) tends to minus infinity on this positive progression, including at $h=-1$ since $1-2KP<0$. A positive $q$ of size $O(1+|g|+|C_n(h)|)$ suffices to fall below $g$. Lagrange's four-square theorem now gives equality, with all coordinates polynomially bounded. For $h=0$ take a representative $0\le q<K$. This gives the positive tail in the statement. Negating every input preserves $Q$ and reverses $F$, giving the other tail.

## 4. The positive levels

Let $h>0$. Then $y\ne0$. Define
$$
           R_0=y Z-YW^t,\qquad R_1=y\mathcal L .
$$
The [scale-one lower bound following (26)](scale-break.md#the-rank-four-cubic) applies after dividing every coordinate by $y$, since $t/y-s/y^2=(h+E)/y^2>0$. Multiply that bound by $y^4$ to obtain
$$
     yg\ \ge\ (1-m/P)y^4+
          2\big((h+E)\|W\|^2+\|R_0\|^2+\|R_1\|^2\big),             \tag{4}
$$
where $m$ is the number of determinant blocks and $P>2m$. Indeed the scale-one table cost is the slack times the squared slot norm plus the squared table error and squared reports. No integrality of the divided point is needed in the estimate.

In particular $g=0$ is impossible. The quantities $y,W,R_0,R_1$ are integral and effectively polynomially bounded in $1+|g|$ by (4), using $h\ge1$. Enumerate their possibilities, respecting all slot definitions. With them fixed, $E$ is known. Recover
$$
             y Z=R_0+YW^t,\qquad yt=h+s+E .                         \tag{5}
$$
Choose the residues of $X,b$ modulo $|y|$ and retain only those for which the right sides of (5) are divisible by $y$. The relation $y\mathcal L=R_1$ is now linear in $X,b$, since the report list is linear and omits $t$. The last equation is
$$
 yg=y^4+\frac{y}{P}\sum_i(J_i^h-y^3)
          +K\big((h+E)\|W\|^2+\|R_0\|^2+\|R_1\|^2\big).            \tag{6}
$$
Every $J_i^h$ is affine in $X,b$ with the passive coordinates and $y$ fixed. Thus (6) too is linear, after clearing the fixed denominator. Conversely (5), the linear equations and the residue conditions give precisely the requested outputs by direct substitution.

Use integer linear elimination for the two remaining coordinates in each residue class. All linear data have polynomial size in the stated absolute parameters. A consistent fixed-dimensional integer linear system has a polynomial-size solution in these data. Take a maximal nonsingular minor, reduce the free coordinates of a solution modulo its absolute determinant, and recover the pivot coordinates by the adjugate. This preserves integrality and bounds the solution. In rank zero use zero for all free coordinates. Substitution into (5) keeps polynomial size. This proves the positive-level assertion.

For fixed $n$ the finitely many remaining attained levels on $h=0$ admit a finite enlargement of the witness constant. Polynomial magnitude in the absolute targets gives polynomial bit length and evaluation verifies a witness in polynomial time. This proves the theorem. The uniform failure on the small axis and the individual NP statement use different quantifiers.

The calculation depends on the direct table implementation and the scale-one estimate. It does not give a decision for unrelated fixed cubic and quadratic pairs. In particular the literal constant slot and the $y^4$ term in (4) are used to bound the scale.

[Arithmetic checks](check_fixed_determinants.py) expand a determinant block and test (3), including the cancellation at $h=-1$. They do not establish the uniformity assertions.
