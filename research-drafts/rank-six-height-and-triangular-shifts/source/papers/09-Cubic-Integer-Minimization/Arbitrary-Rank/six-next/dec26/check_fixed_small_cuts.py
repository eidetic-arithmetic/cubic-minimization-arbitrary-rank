"""Exact arithmetic checks for fixed-small-cuts.md.

Run leancap-run python3 -B check_fixed_small_cuts.py.  SymPy expands the
three local polynomials.  The large interpolation matrix is counted only.
"""
from math import comb, prod
import sympy as S

s, x, z, q, y, v, w = S.symbols("s x z q y v w")
X, Z, Y, V, W = 1-2*s+x, 1-s+z, 1+2*s+y, 1+s+v, 1+w
weights = (10, 15, 15, 15, 18, 15)
denoms = (50, 300, 300, 300, 300, 6)


def equation(L, A, B, C, D, E, k):
    return S.cancel(L**3 * (
        (1-3*s)**3 + A**3 + 2*B**3 + E**3 + 2*D**3 + C**3
        + (1+3*s)**3 - 3*((1-3*s)*A*B+B*E*D+(1+3*s)*C*D)
        - 27*(1+3*s)*s**2 - 6*k*s**3))


def norm(P):
    return sum(abs(c) * prod(S.Rational(1, a)**i for a, i in zip(denoms, m))
               for m, c in P.terms())


for label, args, variables, a0 in [
        ("XZ", (X, X, (1-3*s+q)/X, Y, V, W), (s, x, y, v, q, w), 3),
        ("YV", (Y, X, Z, Y, (1+3*s+q)/Y, W), (s, x, z, y, q, w), 3),
        ("XY", (1, X, Z, Y, V, X*Y-q), (s, x, z, y, q, v), 6)]:
    for k in (-36, 36):
        F = S.Poly(equation(*args, k), *variables, domain=S.ZZ)
        pivot = variables[-1]**2
        assert F.coeff_monomial(pivot) == a0
        T = S.Poly(F.as_expr()-a0*pivot, *variables, domain=S.ZZ)
        for m, _ in T.terms():
            wt = sum(i*j for i, j in zip(m, weights))
            assert wt >= 30 and wt-10*m[-1] >= 15
        assert 3*norm(T)*denoms[-1]**2 < a0
    L = args[0]
    factors = [6*s*L, (1+3*s)*L] + [S.cancel(U*L) for U in args[1:]]
    norms = [norm(S.Poly(B, *variables, domain=S.ZZ)) for B in factors]
    assert max(norms)*3 < 4
    print(label, "local equation, weights and radii pass")

d, K = 4000, 40045
counts = [1]+[0]*(K-1)
for wgt in weights[:-1]:
    for i in range(wgt, K):
        counts[i] += counts[i-wgt]
N = comb(d+6, 6)-comb(d+3, 6)
J = 9*(sum(counts) + sum(counts[:-weights[-1]]))
assert (N, J) == (25664066702676401, 25517091876469380)
assert all(a**10 <= 50**i for a, i in zip(denoms, weights))
assert all(4*a <= 2**i for a, i in zip(denoms, weights))
assert K//5+1 == 8010
assert 6**8010 * 50**4005 * 4**d < 10**15500
assert 3*N < 10**20
h = 3000000
assert h*(N-141*10**11) > (h+15520)*J
assert 141*10**11 > (1+d//2)*7*10**9
assert 2**(5*d)*N < 10**10000
assert N*4**d*2**K < 10**15000
assert 10**20 * 2**d < 10**2000
assert 3010000+15000+2000 < (45-13)*999999//10
print(N, "columns,", J, "constraints, all integer inequalities pass")
