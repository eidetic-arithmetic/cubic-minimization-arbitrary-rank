#!/usr/bin/env python3
"""Checks for Example 2.5: a norm-type cubic with three-dimensional slots.

Let alpha be the real root of T^3 - 4T^2 - 1 (Example 1.2), with conjugates
r0 = alpha, r1 = beta, r2 = conj(beta). Let c(u, v, w) = u^3 + u v^2 + u w^2
+ v^2 w with symmetric trilinear polarization t, so t(a, a, a) = c(a). For
x in Q(alpha)^3, written with nine rational coordinates
x_i = U_i + V_i alpha + W_i alpha^2 (i = 1, 2, 3), put

    C(x) = t(x^{(0)}, x^{(1)}, x^{(2)}),   x^{(j)} = (sigma_j x_1, sigma_j x_2, sigma_j x_3).

We check:
 1. C has rational coefficients (3C is integral), and C(x1, 0, 0) = N(x1).
 2. c has zero radical and its centroid is the scalars (c is indecomposable).
 3. C has zero radical and its centroid is the scalars, so C is a single
    block, and it is not a product of linear forms.
 4. The real slot W = {x : x^{(1)} = x^{(2)} = 0} is three-dimensional,
    B(W, W, V) = 0, and for d in W with d^{(0)} = (1, 0, 0) the form H_d is
    positive semidefinite with kernel exactly W.
 5. The Hermitian identity C(w + y + conj y) = h_w(y) at random points.

Exact rational arithmetic is used for 1-3. Items 4-5 use 60-digit floats.
Run: python3 check_norm_type.py   (needs sympy and mpmath)
"""
import itertools, random
import sympy as sp
import mpmath as mp
from sympy.polys.polyfuncs import symmetrize

mp.mp.dps = 60
u, v, w = sp.symbols("u v w")
c = u**3 + u*v**2 + u*w**2 + v**2*w
cv = (u, v, w)

def polarize(F, vars_, a, b, cc):
    """Symmetric trilinear form t with t(x,x,x) = F(x)."""
    def Fat(p):
        return F.subs(dict(zip(vars_, p)), simultaneous=True)
    add = lambda *ps: [sum(z) for z in zip(*ps)]
    return sp.Rational(1, 6) * (Fat(add(a, b, cc)) - Fat(add(a, b)) - Fat(add(a, cc))
                                - Fat(add(b, cc)) + Fat(a) + Fat(b) + Fat(cc))

def trilinear_tensor(F, vars_):
    n = len(vars_)
    T = {}
    for i, j, k in itertools.product(range(n), repeat=3):
        T[i, j, k] = sp.Rational(sp.diff(F, vars_[i], vars_[j], vars_[k]), 6)
    return T

def centroid_dim(T, n):
    P = sp.symbols("P0:%d" % (n*n)); Pm = sp.Matrix(n, n, P)
    rows = []
    for i, j, k in itertools.product(range(n), repeat=3):
        e1 = sum(Pm[l, i] * T[l, j, k] for l in range(n))
        e2 = sum(Pm[l, j] * T[i, l, k] for l in range(n))
        e3 = sum(Pm[l, k] * T[i, j, l] for l in range(n))
        for e in (e1 - e2, e2 - e3):
            e = sp.expand(e)
            if e != 0:
                rows.append([e.coeff(p) for p in P])
    M = sp.Matrix(rows)
    return n*n - M.rank()

def radical_dim(F, vars_):
    # B(v,-,-) = 0 iff the derivative of F along v vanishes identically
    grads = [sp.Poly(sp.diff(F, x), *vars_) for x in vars_]
    monos = sorted({m for g in grads for m in g.monoms()})
    M = sp.Matrix([[dict(zip(g.monoms(), g.coeffs())).get(m, 0) for m in monos]
                   for g in grads])
    return len(vars_) - M.rank()

# --- 2. the ternary cubic c ------------------------------------------------
assert radical_dim(c, cv) == 0
assert centroid_dim(trilinear_tensor(c, cv), 3) == 1
print("c = u^3 + u v^2 + u w^2 + v^2 w: zero radical, centroid = scalars")

# --- 1. the twisted cubic C ------------------------------------------------
r = sp.symbols("r0:3")
X = sp.symbols("U1 V1 W1 U2 V2 W2 U3 V3 W3")
xs = [[X[3*i] + X[3*i+1]*r[j] + X[3*i+2]*r[j]**2 for i in range(3)] for j in range(3)]
expr = sp.expand(polarize(c, cv, xs[0], xs[1], xs[2]))
# symmetric in r0, r1, r2: express in elementary symmetric functions
res = symmetrize(expr, r[0], r[1], r[2], formal=True)
sym_expr, remainder, defs = res[0], res[1], res[2]
assert remainder == 0
subs = {}
for sym_s, val in defs:
    subs[sym_s] = val
# elementary symmetric values for T^3 - 4T^2 + 0T - 1: e1 = 4, e2 = 0, e3 = 1
e_vals = {r[0] + r[1] + r[2]: 4,
          r[0]*r[1] + r[0]*r[2] + r[1]*r[2]: 0,
          r[0]*r[1]*r[2]: 1}
sym_map = {s: e_vals[sp.expand(val)] for s, val in defs}
C = sp.expand(sym_expr.subs(sym_map))
Cp = sp.Poly(C, *X)
assert all(co.is_rational and 3 % sp.denom(co) == 0 for co in Cp.coeffs())
assert sp.expand(C.subs({X[i]: 0 for i in range(3, 9)}) -
                 (X[0]**3 + 4*X[0]**2*X[1] + 16*X[0]**2*X[2] - 3*X[0]*X[1]*X[2]
                  - 8*X[0]*X[2]**2 + X[1]**3 + 4*X[1]**2*X[2] + X[2]**3)) == 0
print("C has %d monomials, rational coefficients (3C is integral);" % len(Cp.terms()),
      "on x2 = x3 = 0 it is the norm form N of Example 1.2")

# --- 3. zero radical and a single block ------------------------------------
assert radical_dim(C, X) == 0
cd = centroid_dim(trilinear_tensor(C, X), 9)
print("C: zero radical; centroid dimension", cd)
assert cd == 1
# a product of linear forms in 9 variables depends on at most 3 linear forms
# and so has a radical of dimension >= 6; C does not.

# --- 4. the real slot, positivity and the kernel ---------------------------
roots = mp.polyroots([1, -4, 0, -1], maxsteps=200, extraprec=200)
al = [z for z in roots if abs(mp.im(z)) < mp.mpf(10)**-40][0].real
be = [z for z in roots if mp.im(z) > mp.mpf(10)**-40][0]
emb = [al, be, mp.conj(be)]
L = mp.matrix([[1, z, z**2] for z in emb])
Linv = L**-1              # column j: rational coords of the dual vector e_j
def element_with_embeddings(vals):
    """rational-coordinate vector (U,V,W) of the element with embeddings vals"""
    return [sum(Linv[i, j] * vals[j] for j in range(3)) for i in range(3)]
def real_slot_vector(a):
    # x_i with sigma_0(x_i) = a_i, sigma_1 = sigma_2 = 0
    out = []
    for ai in a:
        out += [z.real for z in element_with_embeddings([ai, 0, 0])]
    return out
Cf = sp.lambdify(X, C, "mpmath")
grad = [sp.lambdify(X, sp.diff(C, x), "mpmath") for x in X]
hess = [[sp.lambdify(X, sp.diff(C, x, y), "mpmath") for y in X] for x in X]
W_basis = [real_slot_vector(a) for a in ([1, 0, 0], [0, 1, 0], [0, 0, 1])]
def mpq(q):
    q = sp.Rational(q); return mp.mpf(int(q.p)) / int(q.q)
D3 = {}
for i, j, k in itertools.combinations_with_replacement(range(9), 3):
    val = sp.diff(C, X[i], X[j], X[k])
    if val != 0:
        for perm in set(itertools.permutations((i, j, k))):
            D3[perm] = mpq(val)
# B(W, W, V) = 0: second derivatives of C in two W directions vanish
for p_ in W_basis:
    for q_ in W_basis:
        for k in range(9):
            # third derivative is constant: B(p,q,e_k) = (1/6) sum p_i q_j C_ijk
            val = sum(p_[i] * q_[j] * D3.get((i, j, k), 0)
                      for i in range(9) for j in range(9))
            assert abs(val) < mp.mpf(10)**-40
d = W_basis[0]
assert all(abs(g(*d)) < mp.mpf(10)**-40 for g in grad)       # B(d,d,-) = 0
# H_d(z) = derivative of C along d at z = (1/2) z^T [sum_i d_i Hess_i] z ...
# compute the 9x9 matrix of the quadratic form z -> D_d C(z)
Hm = mp.matrix(9, 9)
for i in range(9):
    for j in range(9):
        Hm[i, j] = sum(d[k] * D3.get((k, i, j), 0) for k in range(9)) / 2
ev = mp.eigsy(Hm)[0]
ev = sorted([ev[i] for i in range(9)])
print("eigenvalues of H_d:", [mp.nstr(e, 6) for e in ev])
assert all(abs(e) < mp.mpf(10)**-25 for e in ev[:3])        # kernel of dim 3
assert all(e > mp.mpf("1e-6") for e in ev[3:])               # positive otherwise
# the kernel is W: H_d vanishes on the W basis
for p_ in W_basis:
    Hp = [sum(Hm[i, j] * p_[j] for j in range(9)) for i in range(9)]
    assert all(abs(z) < mp.mpf(10)**-25 for z in Hp)
print("H_d is positive semidefinite with kernel W (dimension 3)")

# --- 5. Hermitian identity C(w + y + conj y) = h_w(y) ----------------------
# h_w(y) = 6 B(w, y, conj y) = t(w0, y1, conj y1) * 6 * (1/6) * ... computed
# directly: C at the real point with embeddings (w0, y1, conj y1).
random.seed(1)
def point(w0, y1):
    out = []
    for i in range(3):
        out += [z.real for z in element_with_embeddings([w0[i], y1[i], mp.conj(y1[i])])]
    return out
def c_mp(a):
    return a[0]**3 + a[0]*a[1]**2 + a[0]*a[2]**2 + a[1]**2*a[2]
def t_mp(a, b, cc):
    add = lambda *ps: [sum(z) for z in zip(*ps)]
    return (c_mp(add(a, b, cc)) - c_mp(add(a, b)) - c_mp(add(a, cc))
            - c_mp(add(b, cc)) + c_mp(a) + c_mp(b) + c_mp(cc)) / 6
for _ in range(5):
    w0 = [mp.mpf(random.uniform(-2, 2)) for _ in range(3)]
    y1 = [mp.mpc(random.uniform(-2, 2), random.uniform(-2, 2)) for _ in range(3)]
    lhs = Cf(*point(w0, y1))
    rhs = t_mp(w0, y1, [mp.conj(z) for z in y1])
    assert abs(mp.im(rhs)) < mp.mpf(10)**-40
    assert abs(lhs - mp.re(rhs)) < mp.mpf(10)**-35
    # Hermitian in y: h(y1 + y2) expands with conjugate-symmetric cross terms
    y2 = [mp.mpc(random.uniform(-2, 2), random.uniform(-2, 2)) for _ in range(3)]
    cross12 = t_mp(w0, y1, [mp.conj(z) for z in y2])
    cross21 = t_mp(w0, y2, [mp.conj(z) for z in y1])
    assert abs(cross12 - mp.conj(cross21)) < mp.mpf(10)**-40
print("C(w + y + conj y) = t(w, y, conj y), a Hermitian form in y, at random points")
print("all checks passed")
