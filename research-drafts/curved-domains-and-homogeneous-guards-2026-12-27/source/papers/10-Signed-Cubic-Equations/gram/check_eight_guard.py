"""Exact arithmetic checks for eight-guard.md. Uses only the standard library."""
from itertools import product
from math import gcd, isqrt
from random import Random

rng = Random(164927)


def norm(values):
    return sum(z*z for z in values)


def square(z):
    return z >= 0 and isqrt(z)**2 == z


def lucas(a, n, modulus=None):
    """Return consecutive Lucas U terms by doubling, even for huge n."""
    u, v = 0, 1
    for bit in bin(n)[2:]:
        u, v = u*(2*v-a*u), v*v-u*u
        if bit == "1":
            u, v = v, a*v-u
        if modulus:
            u, v = u % modulus, v % modulus
    return u, v


def interpolation():
    # B=C=1. Pick n with 4 C^2 D | u_n. Use Sun's explicit period.
    total = 0
    for A, n in [(4, 32), (4, 64), (6, 48), (8, 64)]:
        D = A*A
        un, un1 = lucas(A, n)
        assert un % (4*D) == 0
        xi, E = un//(4*D), un//4
        F = 4*(A*A-4)*E*E+1
        G = 2*(A+2)*(A-2)**2*E*E-1
        omega = 16*E
        r = un1-A*un//2
        assert r*r == F and r % 2
        period = 4*n*r
        assert lucas(A, period, F) == (0, 1)
        d = period//gcd(period, omega)
        assert gcd(d, xi) == 1
        assert (2*G+2) % (omega*xi) == (F-1) % (omega*xi) == 0

        def residue(L):
            assert L % d == 0
            modulus = omega*F*xi**power
            H, H1 = lucas(2*G, 1+omega*L, modulus)
            assert (H-1) % (omega*F) == 0
            assert ((H1-G*H)**2-(G*G-1)*H*H-1) % modulus == 0
            return (H-1)//(omega*F)

        for power in range(1, 6):
            modulus = xi**power
            for target in (0, 1, -3, xi+11, modulus-1, rng.randrange(modulus)):
                L = d*((target*pow(d, -1, xi)) % xi + xi)
                y = residue(L)
                assert (y-target) % xi == 0
                for level in range(1, power):
                    step = xi**level
                    b = d*((target-y)//step*pow(d, -1, xi) % xi + xi)
                    y2 = residue(L+step*b)
                    assert (y2-y-step*b) % (step*xi) == 0
                    assert gcd(y2-y, modulus) == gcd(step*b, modulus)
                    L, y = L+step*b, y2
                assert (y-target) % modulus == 0
                total += 1
    return total


def quartic(z, d, e):
    U = 1+d*d+e*e
    return (z*z-d-U*U*e)**2-4*U*U*d*e


def radicals():
    total = 0
    for d, e in product(range(-24, 38), repeat=2):
        U = 1+d*d+e*e
        h = 4*U*U*d*e
        roots = set()
        if square(h):
            for sign in (-1, 1):
                y = d+U*U*e+sign*isqrt(h)
                if square(y):
                    roots.update((isqrt(y), -isqrt(y)))
        expected = set()
        if square(d) and square(e):
            expected = {i*isqrt(d)+j*U*isqrt(e)
                        for i, j in product((-1, 1), repeat=2)}
        assert roots == expected
        assert all(quartic(z, d, e) == 0 and abs(z) < U*U for z in roots)
        total += 1
    return total


def residue_words():
    count = 0
    for q in (2, 3, 8):
        for xi in range(1, 140):
            Q = xi*xi
            for first in range(-(xi//4), xi//4+1):
                words = [(pow(first, j, Q)+Q//2) % Q-Q//2 for j in range(1, q+1)]
                if all(4*abs(a) < xi for a in words):
                    assert words == [first**j for j in range(1, q+1)]
                    count += 1
    return count


def budget():
    # A small stand-in for the polynomial O. Test the complete inequality
    # with signed lifts, including very large multiples of xi^2.
    count = 0
    q = 3
    d, e = 9, 25
    U = 1+d*d+e*e
    B = 10**7
    rho = 10*(1+sum(4**(2*j) for j in range(1, q+1)))
    for l, xi, lift in product(range(-4, 5), (10**9, -10**9), (0, 1, -17, 10**15)):
        y = l+xi*xi*lift
        s = 4+xi*xi+y*y
        V = 4*U*(1+s)**(q+2)
        W = 2*U*U*(1+s)
        a = [l**j for j in range(1, q+1)]
        b = [(y**j-v)//(xi*xi) for j, v in enumerate(a, 1)]
        assert all(v+xi*xi*w == y**j for j, (v, w) in enumerate(zip(a, b), 1))
        R = rho*(11-a[1])
        N = (B*B*xi*xi+s+norm(b)+16*V*V*xi*xi*norm(a)+V*V*(2*R-xi*xi)**2)
        for i, j in product((-1, 1), repeat=2):
            M = xi**4*(V*V-W+i*3+j*U*5)
            assert quartic(M//xi**4-V*V+W, d, e) == 0
            assert xi**4*(V*V-3*U*U*(1+s)) <= M <= xi**4*(V*V-(1+s))
            assert (N <= M) == (R > 0)
            if N <= M:
                assert M-N > V*V*xi*xi
            count += 1
    return count


def ratio_edges():
    # Given the weaker predecessor bound, the next edge cannot jump by
    # a multiple of 2M+1. Check both neighboring wrong values.
    count = 0
    for M in (1, 3, 17, 256, 12345, 10**10, 2**191+1):
        m = 2*M+1
        cap = isqrt(M)//16
        limit = isqrt(2*M)
        for _ in range(1000):
            e = rng.randint(-cap, cap)
            x = rng.randint(-limit, limit)
            assert min(abs(m-e*x), abs(-m-e*x)) > cap
            count += 1
    return count


def gram():
    count = 0
    for _ in range(800):
        Y = [rng.randrange(-5, 6) for _ in range(7)]
        w = [1]+[rng.randrange(-5, 6) for _ in range(14)]
        Z = [[rng.randrange(-5, 6) for _ in w] for _ in Y]
        t = norm(Y)+rng.randrange(10)
        expanded = (t*norm(w)+sum(map(norm, Z))
                    -2*sum(y*z*b for y, row in zip(Y, Z) for z, b in zip(row, w)))
        errors = norm(z-y*b for y, row in zip(Y, Z) for z, b in zip(row, w))
        assert expanded == (t-norm(Y))*norm(w)+errors
        count += 1
    return count


def scaled_rows():
    # P=(M-xi^8)(M^3+xi^2) has no constant-in-x lower coefficients.
    # These honest rows use all three Horner slots and a passive congruence.
    count = 0
    for xi in (-97, -43, 37, 101):
        M = xi**8
        m = 2*M+1
        B = 256*(1+3)
        x = (xi, 3+xi*xi)
        X = tuple(m*a for a in x)
        assert B*B*xi*xi+norm(x) < M
        A = max(map(abs, x))
        L = 10
        assert A**L >= isqrt(M)
        p = (-xi**10, xi**2, 0, -xi**8)
        h = [0]*4+[1]
        for j in reversed(range(4)):
            h[j] = M*h[j+1]+p[j]
        assert h[0] == 0 and h[1] == xi*xi
        for v in [1, 3, -1, *h]:
            for i in range(2):
                for j in range(L+1):
                    b = x[i]**j*v
                    assert 2*M*(x[i]*b)+x[i]*b-X[i]*b == 0
                    count += 1
        for i in range(2):
            for j in range(4):
                assert x[i]**L*h[j]-M*(x[i]**L*h[j+1])-x[i]**L*p[j] == 0
        assert x[0]**L*3 + x[0]**(L+2)*1 - x[0]**L*x[1] == 0
    return count


def rays():
    count = 0
    for p in range(-80, 81):
        if p < 0:
            for k, r in product(range(-10, 11), repeat=2):
                d = (p-1)*k-(p+1)*r
                value = d*d+3*r*r-3*k*k
                assert (value > 0) == (k != 0 or r != 0)
                den = 3+(p+1)**2
                assert den*value == (den*r-(p*p-1)*k)**2+3*(-4*p-3)*k*k
                count += 1
        else:
            k, r = 1+(p+1)**2, p*p-1
            d = (p-1)*k-(p+1)*r
            assert r*r+d*d-k*k == -(4*p+1)*k < 0
            count += 1
    return count


if __name__ == "__main__":
    for check in (interpolation, radicals, residue_words, budget, ratio_edges,
                  gram, scaled_rows, rays):
        print(check.__name__, check())
