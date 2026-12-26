#!/usr/bin/env python3
"""Checks for the running example (Examples 1.2, 2.8, 6.3 and 19.4).

The instance is p(T) = T^3 - 4T^2 - 1, alpha its real root, K = Q(alpha),
coordinates x = (U, V, W) for U + V*alpha + W*alpha^2, the objective
f = N(U, V, W) = N_{K/Q}(U + V alpha + W alpha^2) and the cone K = R^3_{>=0}.

Exact integer and rational arithmetic is used for every identity and for
the enumeration. mpmath (60 digits) is used only for the real and complex
embeddings, and every floating comparison has a wide margin.

Run: python3 check_running_example.py   (needs sympy and mpmath)
"""
import itertools
import sympy as sp
import mpmath as mp

mp.mp.dps = 60
U, V, W, T = sp.symbols("U V W T")
p = T**3 - 4*T**2 - 1

# --- the field -------------------------------------------------------------
assert sp.Poly(p, T).is_irreducible
disc = sp.discriminant(p, T)
assert disc == -283 and sp.isprime(283)          # one real, two complex roots
roots = mp.polyroots([1, -4, 0, -1], maxsteps=200, extraprec=200)
alpha = [r for r in roots if abs(mp.im(r)) < mp.mpf(10)**-40][0].real
beta = [r for r in roots if mp.im(r) > mp.mpf(10)**-40][0]
assert 4 < alpha < 5
assert abs(alpha * abs(beta)**2 - 1) < mp.mpf(10)**-50   # N(alpha) = 1
delta = alpha - 4

# multiplication by alpha on (U, V, W): alpha^3 = 4 alpha^2 + 1
M = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 4]])  # column j = alpha * basis_j
def mul_alpha(x):  return (x[2], x[0], x[1] + 4*x[2])
def div_alpha(x):  return (x[1], x[2] - 4*x[0], x[0])
for x in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (2, -3, 5)]:
    assert tuple(M * sp.Matrix(x)) == mul_alpha(x)
    assert div_alpha(mul_alpha(x)) == x

# the norm form, exactly
N = sp.expand((U*sp.eye(3) + V*M + W*M**2).det())
print("N(U,V,W) =", N)
assert N.subs({U: 1, V: 0, W: 0}) == 1 and N.subs({U: 0, V: 1, W: 0}) == 1
Nf = sp.lambdify((U, V, W), N, "mpmath")

def lam(x, r):  return x[0] + x[1]*r + x[2]*r**2
def lam0(x):    return lam(x, alpha)
def lam1(x):    return lam(x, beta)
for x in [(1, 2, 3), (5, 0, 7), (3, -1, 2)]:
    assert abs(Nf(*x) - lam0(x) * abs(lam1(x))**2) < mp.mpf(10)**-40
    assert sp.Integer(N.subs({U: x[0], V: x[1], W: x[2]})) == N.subs({U: x[0], V: x[1], W: x[2]})
# N is invariant under multiplication by alpha (exact polynomial identity)
assert sp.expand(N.subs({U: W, V: U, W: V + 4*W}, simultaneous=True) - N) == 0

# --- Section 1: the singular ray and the cone ------------------------------
# real singular direction: the coefficients of (T - beta)(T - conj beta)
d = (1/alpha, delta, mp.mpf(1))
assert all(c > 0 for c in d)                     # interior of the orthant
assert abs(lam1(d)) < mp.mpf(10)**-50            # lambda1(d) = lambda2(d) = 0
grad = [sp.diff(N, s) for s in (U, V, W)]
gradf = [sp.lambdify((U, V, W), g, "mpmath") for g in grad]
assert all(abs(g(*d)) < mp.mpf(10)**-45 for g in gradf)   # B(d, d, -) = 0
# H_d(z) = directional derivative of N along d = lambda0(d) |lambda1(z)|^2
for z in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (2, -1, 3)]:
    Hd = sum(gradf[i](*z) * d[i] for i in range(3))
    assert abs(Hd - lam0(d) * abs(lam1(z))**2) < mp.mpf(10)**-40
print("d =", [mp.nstr(c, 12) for c in d], " lambda0(d) =", mp.nstr(lam0(d), 12))
print("alpha =", mp.nstr(alpha, 15), " delta =", mp.nstr(delta, 15),
      " |beta| =", mp.nstr(abs(beta), 15))
# positivity on the orthant: lambda0(x) >= U + V + W there since alpha > 1

# distance of alpha^k to the line R d, and the wall values
dn = mp.sqrt(sum(c*c for c in d))
def dist_to_line(x):
    t = sum(x[i]*d[i] for i in range(3)) / dn**2
    return mp.sqrt(sum((x[i] - t*d[i])**2 for i in range(3)))
x = (1, 0, 0)
rows = []
for k in range(0, 31):
    if k in (0, 1, 2, 5, 10, 20, 30):
        rows.append((k, x, dist_to_line(x), min(x)))
    x = mul_alpha(x)
print("k, alpha^k, dist to R d, min coordinate:")
for k, x, dd, m in rows:
    print(" ", k, x, mp.nstr(dd, 6), m)
# the transverse part shrinks like |beta|^k = alpha^(-k/2)
x = (1, 0, 0)
for k in range(1, 61):
    x = mul_alpha(x)
    ratio = dist_to_line(x) * alpha**(mp.mpf(k)/2)
    assert mp.mpf("0.05") < ratio < mp.mpf(5), (k, ratio)

# One step of the flag induction of Section 1 for y = alpha^k: the largest
# coordinate is W, w = y/W -> d (normalized with W-coordinate 1), and the
# residual y - W(y) d is O(|beta|^k).
x = (1, 0, 0)
for k in range(1, 61):
    x = mul_alpha(x)
    if k >= 3:
        assert x[2] == max(x)
        res = mp.sqrt(sum((x[i] - x[2]*d[i])**2 for i in range(3)))
        assert res < 3 * abs(beta)**k, (k, res)
print("flag step: residual alpha^k - W_k d = O(|beta|^k) for 3 <= k <= 60")
# positivity: N(x) >= 1 at nonzero lattice points of the orthant, since
# lambda0(x) >= U+V+W >= 1 there and lambda1(x) != 0 (d is irrational).
# alpha is a fundamental unit: log(alpha) equals the regulator 1.40134232731
# of the field 3.1.283.1 in the LMFDB (the same field, disc -283), whose
# class number is 2. So the units of norm one are exactly the powers of alpha.
assert abs(mp.log(alpha) - mp.mpf("1.40134232731")) < mp.mpf(10)**-10

# --- Section 2: the block and the triple ------------------------------------
# N = lambda0 lambda1 lambda2 is trilinear in the three lines dual to the
# lambdas; the real one is R d. Equality 3 dim W = dim V = 3.
# Indecomposability: over Qbar, N = lambda0 lambda1 lambda2 is the form xyz,
# whose centroid is the scalars. We check exactly that the centroid
# equations B(Pu,v,w) = B(u,Pv,w) = B(u,v,Pw) have only scalar solutions,
# so N is a single block. (Multiplication by k in K is not in the centroid:
# it multiplies the three slots by different conjugates of k.)
P = sp.Matrix(3, 3, sp.symbols("p0:9"))
X = sp.Matrix([U, V, W])
Y = sp.Matrix(sp.symbols("y0:3")); Z = sp.Matrix(sp.symbols("z0:3"))
Hs = sp.hessian(N, (U, V, W))
def trilinear(a, b, c):
    # B(a,b,c) = (1/6) sum_ij Hess(N)(a)_ij b_i c_j, polarized in a
    out = 0
    for i, j, k in itertools.product(range(3), repeat=3):
        coeff = sp.diff(N, [U, V, W][i], [U, V, W][j], [U, V, W][k])
        out += coeff * a[i] * b[j] * c[k]
    return sp.expand(out / 6)
eqs = []
B1 = trilinear(P*X, Y, Z); B2 = trilinear(X, P*Y, Z); B3 = trilinear(X, Y, P*Z)
for e in (B1 - B2, B2 - B3):
    eqs += sp.Poly(e, *X, *Y, *Z).coeffs()
sol = sp.solve(eqs, list(P), dict=True)
assert len(sol) == 1
free = sorted({s for v in sol[0].values() for s in sp.sympify(v).free_symbols}
              | (set(P) - set(sol[0].keys())), key=str)
print("centroid dimension =", len(free), "(scalars only, so N is one block)")
assert len(free) == 1
assert all(sp.simplify(sol[0].get(P[i, j], P[i, j]) - (free[0] if i == j else 0)) == 0
           for i in range(3) for j in range(3))

# --- Section 6: units, orbits and the bounded representatives --------------
# alpha^{-1}(U,V,W) = (V, W - 4U, U): it leaves the orthant iff W < 4U.
# Every orthant point x != 0 is alpha^k y0 with k >= 0 and y0 in the orthant,
# W(y0) < 4 U(y0) (apply alpha^{-1} while W >= 4U; lambda0 drops by alpha
# each time and lambda0 >= U+V+W >= 1, so this stops).
b = 5
# Bound for representatives. Write x = lambda0(x) e0 + 2 Re(lambda1(x) e1)
# with (e0, e1, e2) dual to (lambda0, lambda1, lambda2). For y0 as above,
# lambda0(y0) >= 1 and N = lambda0 |lambda1|^2 <= b give |lambda1(y0)|^2 <= b.
# z = alpha^{-1} y0 has lambda0(z) = lambda0(y0)/alpha, |lambda1(z)| =
# alpha^{1/2} |lambda1(y0)|, and middle coordinate W(y0) - 4U(y0) < 0:
#   lambda0(z) e0[1] + 2 Re(lambda1(z) e1[1]) < 0,
# so lambda0(z) < 2 sqrt(b alpha) |e1[1]| / e0[1] since e0[1] > 0.
Lm = mp.matrix([[1, alpha, alpha**2], [1, beta, beta**2],
                [1, mp.conj(beta), mp.conj(beta)**2]])
Em = Lm**-1
e0 = [Em[i, 0].real for i in range(3)]; e1 = [Em[i, 1] for i in range(3)]
assert all(abs(Em[i, 0].imag) < mp.mpf(10)**-50 for i in range(3))
assert all(c > 0 for c in e0)
lam0_bound = alpha * 2 * mp.sqrt(b * alpha) * abs(e1[1]) / e0[1]
box = [int(mp.floor(lam0_bound * e0[i] + 2 * mp.sqrt(b) * abs(e1[i]))) + 1
       for i in range(3)]
print("representatives satisfy lambda0(y0) <", mp.nstr(lam0_bound, 8),
      "and lie in [0,%d]x[0,%d]x[0,%d]" % tuple(box))
import numpy as np
coeffs = sp.Poly(N, U, V, W).terms()
def N_np(u, v, w):
    out = np.zeros(np.broadcast(u, v, w).shape, dtype=np.int64)
    for (i, j, k), c in coeffs:
        out = out + int(c) * u**i * v**j * w**k
    return out
reps = []
for u in range(box[0] + 1):
    v, w = np.meshgrid(np.arange(box[1] + 1, dtype=np.int64),
                       np.arange(min(box[2], 4*u - 1) + 1 if u > 0 else 0,
                                 dtype=np.int64), indexing="ij")
    if v.size == 0:
        continue
    vals = N_np(np.int64(u), v, w)
    for vi, wi in zip(*np.nonzero(vals <= b)):
        x = (u, int(v[vi, wi]), int(w[vi, wi]))
        if x != (0, 0, 0):
            n = int(N.subs({U: x[0], V: x[1], W: x[2]}))   # exact recheck
            assert 0 < n <= b
            reps.append((x, n))
reps.sort(key=lambda r: (r[1], r[0]))
print("representatives y0 (W < 4U) with N(y0) <= %d:" % b)
for x, n in reps:
    print("   N =", n, " y0 =", x)

# brute force cross-check in a large box
Lbox = 300
rep_set = {x for x, _ in reps}
found = []
ar = np.arange(Lbox + 1, dtype=np.int64)
for u in range(Lbox + 1):
    v, w = np.meshgrid(ar, ar, indexing="ij")
    vals = N_np(np.int64(u), v, w)
    for vi, wi in zip(*np.nonzero(vals <= b)):
        x = (u, int(v[vi, wi]), int(w[vi, wi]))
        if x != (0, 0, 0):
            found.append(x)
for x in found:
    n = int(N.subs({U: x[0], V: x[1], W: x[2]}))
    assert 0 < n <= b
    y, k = x, 0
    while y[2] >= 4*y[0]:
        y = div_alpha(y); k += 1
        assert min(y) >= 0
    assert y in rep_set, (x, y)
print("orthant points with N <= %d in [0,%d]^3: %d; each is alpha^k y0"
      % (b, Lbox, len(found)))
# conversely every representative has an infinite forward orbit in N^3
for x, n in reps:
    y = x
    for k in range(40):
        y = mul_alpha(y); assert min(y) >= 0

# --- Section 19: closure ----------------------------------------------------
# X = {x in N^3 : N(x) <= b} is {0} together with the orbits
# {alpha^k y0 : k >= 0}. Each orbit is infinite and stays in the orthant, so
# the closure of X is the origin together with the level surfaces N = m
# for the values m = N(y0) (Remark 19.3).
assert N.subs({U: 0, V: 0, W: 0}) == 0
levels = sorted({n for _, n in reps})
print("Zariski closure of X: the origin and the surfaces N = m for m in", levels)
# a level surface lambda0 lambda1 lambda2 = m != 0 contains no line: along a
# line each lambda_i is affine in t, and a product of affine functions is
# constant only if each factor is. So an arithmetic progression in X has at
# most 7 terms (at most one is 0; 8 terms put 4 on one surface).
# no multiplicative relation: alpha^n has three distinct conjugates for n != 0
for n in range(1, 25):
    a_n = alpha**n; b_n = beta**n
    assert abs(b_n - mp.conj(b_n)) > mp.mpf(10)**-30
print("all checks passed")
