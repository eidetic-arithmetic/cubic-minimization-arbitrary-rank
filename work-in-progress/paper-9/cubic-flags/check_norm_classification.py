#!/usr/bin/env python3
"""Checks for Theorem 2.6 and Remark 2.7: the classification of norm-type orbits.

K = Q(alpha), alpha the real root of T^3 - 4T^2 - 1 (Example 1.2), with
embeddings r0 = alpha (real), r1, r2 = conj(r1). L is the Galois closure,
Gal(L/Q) = S3 permuting r0, r1, r2. U = K^k with rational coordinates
u_i = a_i + b_i alpha + c_i alpha^2.

For K-linear forms phi_0, phi_1, phi_2 on U put
    C(u) = Tr_{L/Q}( phi_0(u) * sigma_1(phi_1(u)) * sigma_2(phi_2(u)) )
         = sum over permutations p of S3 of prod_j phi_j^{(p(j))}(u),
where phi^{(m)} is phi evaluated at r_m. Its trilinear form T has
coefficients in L.

A. (k = 3) C has integer coefficients, zero radical and centroid the
   scalars, so it is a single block; it vanishes when any slot is zero, so it
   is trilinear in the three conjugate slots; its coefficient tensor
   t_{ijl} = T(e_i^{(0)}, e_j^{(1)}, e_l^{(2)}) is S3-equivariant
   identically in r0, r1, r2 and has non-real entries.
B. (k = 2) The rational cubics on Q^6 that are trilinear in the three
   conjugate slots of K^2 form a space of dimension k^3 = 8.
C. (k = 2) A generic 2x2x2 tensor has rank two, so the k = 2 instance of
   the construction can split. Here the centroid is the imaginary quadratic
   field Q(sqrt(-22)): over Q-bar the cubic has two blocks, exchanged by
   complex conjugation. So this rational cubic is trilinear in the three
   slots but is not norm-type, which shows that the hypothesis of the
   converse in Theorem 2.6 is needed.

Exact integer arithmetic is used for coefficients, radicals and centroids
(centroid ranks modulo a large prime, which bound the rational nullity from
above, and an exact rational nullspace in C). Trilinearity and B use 60- and
30-digit floats.
Run: python3 check_norm_classification.py   (needs sympy and mpmath)
"""
import itertools, random
from fractions import Fraction
import sympy as sp
import mpmath as mp

mp.mp.dps = 60
r = sp.symbols("r0:3")
Z = sp.Symbol("Z")
roots = mp.polyroots([1, -4, 0, -1], maxsteps=200, extraprec=200)
al = [z for z in roots if abs(mp.im(z)) < mp.mpf(10)**-40][0].real
be = [z for z in roots if mp.im(z) > mp.mpf(10)**-40][0]
emb = [al, be, mp.conj(be)]
Vd = mp.matrix([[1, z, z**2] for z in emb])
Vinv = Vd**-1

def setup(k):
    X = sp.symbols(" ".join("a%d b%d c%d" % (i, i, i) for i in range(1, k + 1)))
    elem = lambda i, root: X[3*i] + X[3*i+1]*root + X[3*i+2]*root**2
    return X, elem

def trace_term(phis, X, elem, k):
    def phi_at(j, m):
        return sum(phis[j][i].subs(Z, r[m]) * elem(i, r[m]) for i in range(k))
    return sum(sp.Mul(*[phi_at(j, perm[j]) for j in range(3)])
               for perm in itertools.permutations(range(3)))

def integer_cubic(expr, X):
    """The coefficients are symmetric functions of algebraic integers, hence
    integers. Evaluate each at the roots to 60 digits and round, asserting it
    is within 1e-40 of an integer."""
    P = sp.Poly(sp.expand(expr), *X)
    out = 0
    for m, co in P.terms():
        val = sp.lambdify(r, co, "mpmath")(*emb)
        n = int(mp.nint(mp.re(val)))
        assert abs(val - n) < mp.mpf(10)**-40
        if n:
            out += n * sp.Mul(*[x**e for x, e in zip(X, m)])
    return sp.expand(out)

def radical_dim(F, X):
    grads = [sp.Poly(sp.diff(F, x), *X) for x in X]
    monos = sorted({m for g in grads for m in g.monoms()})
    M = sp.Matrix([[dict(zip(g.monoms(), g.coeffs())).get(m, 0) for m in monos]
                   for g in grads])
    return len(X) - M.rank()

def centroid_rows(F, X):
    n = len(X)
    D = {}
    for i, j, l in itertools.combinations_with_replacement(range(n), 3):
        val = int(sp.diff(F, X[i], X[j], X[l]))
        for perm in set(itertools.permutations((i, j, l))):
            D[perm] = val
    rows = []
    for i, j, l in itertools.product(range(n), repeat=3):
        e = [[0]*(n*n) for _ in range(3)]
        for m in range(n):
            e[0][m*n + i] += D[m, j, l]
            e[1][m*n + j] += D[i, m, l]
            e[2][m*n + l] += D[i, j, m]
        for row in ([a - b for a, b in zip(e[0], e[1])],
                    [a - b for a, b in zip(e[1], e[2])]):
            if any(row):
                rows.append(row)
    return rows

def rref(rows, p=None):
    """reduced row echelon form over GF(p) or, if p is None, over Q"""
    M = [[(x % p) if p else Fraction(x) for x in row] for row in rows]
    piv, rank = [], 0
    for col in range(len(M[0])):
        r_ = next((i for i in range(rank, len(M)) if M[i][col]), None)
        if r_ is None:
            continue
        M[rank], M[r_] = M[r_], M[rank]
        inv = pow(M[rank][col], p - 2, p) if p else 1 / M[rank][col]
        M[rank] = [(x * inv) % p if p else x * inv for x in M[rank]]
        for i in range(len(M)):
            if i != rank and M[i][col]:
                f = M[i][col]
                M[i] = [((a - f*b) % p) if p else a - f*b for a, b in zip(M[i], M[rank])]
        piv.append(col); rank += 1
    return M[:rank], piv

def centroid_dim(F, X, p=1000000007):
    """the scalars always lie in the centroid, and the nullity modulo p bounds
    the rational nullity from above"""
    n = len(X)
    return n*n - len(rref(centroid_rows(F, X), p)[1])

def coords_from_slots(svals, k):
    out = []
    for i in range(k):
        vals = [svals[m][i] for m in range(3)]
        out += [sum(Vinv[row, m] * vals[m] for m in range(3)) for row in range(3)]
    return out

random.seed(2)
rnd = lambda: mp.mpc(random.uniform(-2, 2), random.uniform(-2, 2))

# --- A. k = 3: a single block whose trilinear form is not rational ---------
k = 3
X, elem = setup(k)
phis = [(1 + 0*Z, Z, 2 - Z), (Z, 1 + Z**2, 1 + 0*Z), (2 - Z, Z, Z**2)]
C = integer_cubic(trace_term(phis, X, elem, k), X)
print("A. k = 3: C has %d monomials, integer coefficients" % len(sp.Poly(C, *X).terms()))
assert radical_dim(C, X) == 0
assert centroid_dim(C, X) == 1
print("   zero radical; centroid = scalars, so C is a single block")
Cf = sp.lambdify(X, C, "mpmath")
for zero_slot in range(3):
    for _ in range(3):
        sv = [[rnd() for _ in range(k)] for _ in range(3)]
        sv[zero_slot] = [0]*k
        assert abs(Cf(*coords_from_slots(sv, k))) < mp.mpf(10)**-40
print("   C vanishes when any slot is zero: it is trilinear in the three slots")

def t_entry(idx):
    tot = 0
    for perm in itertools.permutations(range(3)):
        prod = 1
        for j in range(3):
            m = perm[j]                      # phi_j is evaluated in slot m
            prod *= phis[j][idx[m]].subs(Z, r[m])
        tot += prod
    return sp.expand(tot)
tens = {idx: t_entry(idx) for idx in itertools.product(range(k), repeat=3)}
for g in itertools.permutations(range(3)):
    sub = {r[m]: r[g[m]] for m in range(3)}
    for idx, val in tens.items():
        new_idx = tuple(idx[g.index(m)] for m in range(3))
        assert sp.expand(val.subs(sub, simultaneous=True) - tens[new_idx]) == 0
num = {idx: complex(sp.N(val.subs({r[0]: al, r[1]: be, r[2]: mp.conj(be)}), 30))
       for idx, val in tens.items()}
nonreal = [idx for idx, z in num.items() if abs(z.imag) > 1e-12]
assert nonreal
assert all(abs(num[(i, j, l)].conjugate() - num[(i, l, j)]) < 1e-12 for i, j, l in num)
print("   t is S3-equivariant; t%s = %.5f%+.5fi is not real, so t is not rational"
      % (nonreal[0], num[nonreal[0]].real, num[nonreal[0]].imag))

# --- B. k = 2: dimension of slot-trilinear rational cubics ----------------
mp.mp.dps = 30
k = 2
monos = list(itertools.combinations_with_replacement(range(3*k), 3))
rows = []
for _ in range(14):
    sv = [[rnd() for _ in range(k)] for _ in range(3)]
    x = coords_from_slots(sv, k)
    base = [x[a]*x[b]*x[c] for a, b, c in monos]
    for m in range(3):
        sc = [list(v) for v in sv]; sc[m] = [2*z for z in sc[m]]
        y = coords_from_slots(sc, k)
        rows.append([y[a]*y[b]*y[c] - 2*bv for (a, b, c), bv in zip(monos, base)])
A = mp.matrix(2*len(rows), len(monos))
for i, row in enumerate(rows):
    for j, z in enumerate(row):
        A[2*i, j] = mp.re(z); A[2*i+1, j] = mp.im(z)
s = mp.svd_r(A, compute_uv=False)
s = sorted(s[i] for i in range(len(monos)))
null = sum(1 for z in s if z < mp.mpf(10)**-20)
print("B. k = 2: rational cubics on Q^6 trilinear in the slots of K^2 form a space"
      " of dimension %d (next singular value %s)" % (null, mp.nstr(s[null], 4)))
assert null == k**3
mp.mp.dps = 60

# --- C. k = 2: the generic construction splits over a real quadratic field --
X, elem = setup(k)
phis2 = [(1 + 0*Z, Z), (Z, 1 + Z**2), (2 - Z, Z)]
C2 = integer_cubic(trace_term(phis2, X, elem, k), X)
assert radical_dim(C2, X) == 0
n = len(X)
R, piv = rref(centroid_rows(C2, X))
free = [c for c in range(n*n) if c not in piv]
assert len(free) == 2
basis = []
for fcol in free:
    vec = [Fraction(0)]*(n*n); vec[fcol] = Fraction(1)
    for row, pc in zip(R, piv):
        vec[pc] = -row[fcol]
    basis.append(sp.Matrix(n, n, [sp.Rational(v.numerator, v.denominator) for v in vec]))
lam = sp.Symbol("lam")
P = next(b for b in basis if not (b - b[0, 0]*sp.eye(n)).is_zero_matrix)
quad = [f for f, e in sp.factor_list(P.charpoly(lam).as_expr())[1]
        if sp.degree(f, lam) == 2]
assert quad
disc = sp.discriminant(quad[0], lam)
assert disc < 0
print("C. k = 2: zero radical, centroid of dimension 2 generated by an element"
      " with minimal polynomial %s, discriminant %s < 0:" % (quad[0], disc))
print("   the centroid is an imaginary quadratic field, so complex conjugation"
      " exchanges the two blocks and the cubic is not norm-type")
print("all checks passed")
