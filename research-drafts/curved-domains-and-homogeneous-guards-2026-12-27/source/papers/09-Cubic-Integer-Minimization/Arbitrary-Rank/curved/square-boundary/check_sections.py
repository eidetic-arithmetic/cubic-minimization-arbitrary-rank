"""Exact polynomial and integer tests for sections, parity, and height transfers.

The algebra is over ZZ[m], never numerical interpolation. The sampled paths
illustrate the universal arguments of One-versus-Two.tex.
"""

from itertools import product
from math import isqrt
from random import Random

from sympy.polys.domains import GF, ZZ
from sympy.polys.rings import ring

Z, m = ring("m", ZZ)
F, y = ring("m", GF(2))


def dot(a, b):
    return sum(x*t for x, t in zip(a, b, strict=True))


def norm(a):
    return dot(a, a)


def four(n):
    """Find one decomposition for a fixed constant (never a polynomial)."""
    squares = {i*i: i for i in range(isqrt(n)+1)}
    for i, j, k in product(squares, repeat=3):
        l = n-i-j-k
        if l in squares:
            return [squares[t] for t in (i, j, k, l)]
    raise AssertionError(n)


def trace(n, c, modified):
    # p1^2=p2, p3=1. The witness may be signed.
    p = [n, n*n, 1]
    P = norm(p)
    if modified:
        q = [m+c, 0, 0, 0]
        K = P + (m+c)**2 - m
        s = [K, K-1, m+c-1] + four(P+2*c-3) + [0]*4
    else:
        q = [0]*4
        K = 1 + P + m*m
        s = [m, *p, m, K, K-1]
    h = [Z(a) for a in [1, *p, *q, *s]]
    k = len(h)
    assert k == 2*len(p)+(13 if modified else 9)
    assert norm(h) == 2*K*K
    x = [2*K*t for t in h]
    Y = [a*b for a in h for b in h]
    assert h == Y[::k]
    v = x + Y
    w = [2*K*K*a for a in v]
    u, W = w[:k], w[k:]
    U, H = dot(v, w), norm(v+w)
    assert [max(t.degree() for t in a) for a in (v, w)] == [4, 8]
    assert (U.degree(), H.degree()) == (12, 16)
    # Evaluate the cubic in expanded form, with no assumed cancellation.
    twice_Q = [sum((Y[k*i+j]+Y[k*j+i])*x[j] for j in range(k))
               for i in range(k)] + [a*b for a in x for b in x]
    E = (H*(1+norm(v))-norm(v+w)+U**2-2*U*dot(v, w)
         + 3*norm(w)-3*dot(u+W, twice_Q))
    reports = [W[0]-sum(Y[::k+1]), W[k+1]-W[2*k], W[3*k]-W[0], W[k]-n*W[0]]
    G = E + norm(reports)
    assert E == G == 0
    assert 2*norm(Y[::k]) == x[0]**2
    assert x[0].set_ring(F) == 0 and h[0] == 1
    D = (10**5*(k+3))**2*G + norm(h[1:8]) - x[0]
    if modified:
        z = h[8]
        D += z + (x[0]-2*z)**2
        assert z == K and D == m and D.diff(m).set_ring(F) == 1
    else:
        assert D == P-2*K and D.diff(m).set_ring(F) == 0


def parity():
    # Include nonconstant bases even when polynomial functions over F_2
    # agree at both elements. Identity of functions would be too weak.
    assert y*y != y and all(i*i == i for i in (0, 1))
    count = 0
    for a, b, c in product(range(-2, 3), repeat=3):
        xi = m**3 + a*m*m + b*m + c
        M = xi**28 + a + b*xi**2 + c*xi**4
        error = m**9 + m - 1
        value = 128**2 * error + (xi + m)**2 + 4*(M-xi**28)**2 - M
        # Differentiate before reduction. PolyElement.diff in characteristic
        # two can retain dictionary entries with zero coefficient.
        assert M.diff(m).set_ring(F) == value.diff(m).set_ring(F) == 0
        assert all(i % 2 == 0 for (i,), a in value.set_ring(F).items() if a)
        assert value.set_ring(F) != y
        count += 1
    return count


def transfers():
    # f on the boundary may have harmless common-kernel drift off it.
    # The shifted height cost can also be much smaller on a strict fibre.
    rng = Random(20261228)
    count = 0
    for r in range(1, 7):
        for _ in range(250):
            x = [rng.randrange(-8, 9) for _ in range(r)]
            s = norm(x) + sum(x) - 4
            b = rng.randrange(-12, 6)
            L = rng.randrange(-18, 19)
            # On the boundary f=(2v-t)^2+||x||^2. Drop the term in u.
            t = s+rng.randrange(0, 19)
            u = rng.randrange(-100, 101)
            v = rng.randrange(-30, 31)
            base = (2*v-t)**2 + norm(x)
            f = base + b*t*(t-s) + L*(t-s)*u
            g = f - L*(t-s)*u + (abs(b)+2)*t*(t-s)
            assert g == base + (b+abs(b)+2)*t*(t-s)
            if t == s:
                assert g == f
            # Congruence split is necessary for the initial heights.
            j = (t-s) % 2
            vp = v-(t-s-j)//2
            assert (2*vp-(s+j))**2 + norm(x) == base
            count += 1
    assert min((2*v-1)**2 for v in range(-2, 3)) == 1
    assert (2*1-2)**2 == 0
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization")
    for n in (-3, 0, 1, 2, 4):
        trace(n, 2, False)
        for c in (2, 3, 11):
            trace(n, c, True)
    print("ZZ[m]: 15 exact modified sections, 5 original escapes, degrees 4/8/12/16")
    print("First-column norm identity and mod-two derivatives: 20 trace lifts")
    print("Digit parity examples in F_2[m]:", parity())
    print("Height shifts and common-kernel corrections:", transfers())
