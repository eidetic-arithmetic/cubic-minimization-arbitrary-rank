"""Explicit lifts for two-free.md, including the full cubic before completing squares.

The four-square helper uses python-flint to find candidates. Every representation
is verified by an exact integer equality.
"""
from itertools import combinations
from math import isqrt
from random import Random

from flint import fmpz


C = 300**2
rng = Random(2271226)


def sq(a):
    return sum(x*x for x in a)


def dot(a, b):
    assert len(a) == len(b)
    return sum(x*y for x, y in zip(a, b))


def four(n):
    m, fac = n, 1
    while m and m % 4 == 0:
        m //= 4
        fac *= 2
    if not m:
        return (0,)*4
    for _ in range(10000):
        a = rng.randrange(1 << 18)*2+int(m % 4 >= 2)
        b = rng.randrange(1 << 18)*2+int(m % 4 == 3)
        p = m-a*a-b*b
        if p < 5 or not fmpz(p).is_probable_prime():
            continue
        assert p % 4 == 1
        u, v = p, int(fmpz(p-1).sqrtmod(fmpz(p)))
        while v*v > p:
            u, v = v, u % v
        w = isqrt(p-v*v)
        out = tuple(fac*i for i in (a, b, v, w))
        if sq(out) == n:
            return out
    raise ArithmeticError("four-square candidate search")


def cost(x, w, z, L3, H, U, V):
    # L3 = three times the target, even for noisy rows.
    D = sq(w)
    j = dot(w, z)
    assert sq(w)+sq(z) <= 25*(1+H-x*x)
    raw = (225*(H+1)*D-150*x*dot(w, L3)+25*sq(L3)
           +9*(U*U-2*U*D+V*V-2*V*j))
    slack = 25*(H+1-x*x)-D-sq(z)
    minors = D*sq(z)-j*j
    assert minors >= 0
    if len(w) < 40:
        assert minors == sum((w[i]*z[k]-w[k]*z[i])**2
                             for i, k in combinations(range(len(w)), 2))
    assert raw == (9*(slack*D+(U-D)**2+(V-j)**2+minors)
                   +25*sum((3*x*a-b)**2 for a, b in zip(w, L3)))
    return raw*(C//9)


def noisy():
    for _ in range(1800):
        data = [rng.randrange(-40, 41) for _ in range(16)]
        x, m, p, u, v, w, r, h, k, *other = data
        W = (5, 4*m, 5*u, 4*v, 5*r)
        Z = (3*m, 5*p, 3*v, 5*w, 5*h)
        L3 = (15*u, 12*v, 15*(m-r), 25*p-20*h, 0)
        H = sq(data[:9])-k*k+abs(k)
        assert sq(W)+sq(Z) == 25*(1+H-x*x-abs(k))
        cost(x, W, Z, L3, H, other[0], other[1])
    return 1800


def table(x, a, n, extra):
    # P = a^2+b, and the moving input a=n.
    J = 120
    K = 2*J
    b = -a*a
    R = x*x*a+x**4*b
    M = x**K+R
    assert M % 25 == 0
    symbols = dict(one=1, a=a, b=b, aa=a*a, ab=a*b, bb=b*b,
                   qa=b, qb=0, qaa=2*a*b+x*x*b*b, qab=0, qbb=0)
    W, Z, L3, base = [], [], [], [x]
    readings = {}
    N = x*x+4*R*R+sq(extra[:4])+2*sq(extra[4:])
    for name, value in symbols.items():
        for l in range(4):
            start = R**l*value
            if (name, l) != ("one", 0):
                N += start*start
            if l == 3:
                p = 3*M*start//5
                base.extend((start, p))
                W.append(5*start)
                Z.append(5*p)
                L3.append(0)
                continue
            vs, ps, ss = [], [], []
            s = start
            for i in range(K):
                v = M*s
                p = 12*M*v//25
                assert 25*p == 12*M*v
                if (name, l, i) != ("one", 0, 0):
                    base.append(s)
                base.extend((v, p))
                W.extend((5*s, 4*v))
                Z.extend((3*v, 5*p))
                if not l and i == J-1 and name in ("a", "b", "aa", "ab", "bb"):
                    N += 256*s*s
                vs.append(v)
                ps.append(p)
                ss.append(s)
                if i < 12:
                    readings[name, l, i] = v
                s *= x
            for i in range(1, K):
                L3.extend((15*ss[i], 12*vs[i]))
            h = R*start
            Zh = 3*M*h if l < 2 else 5*(3*M*h//5)
            L3.extend((15*(vs[0]-h), 25*ps[0]-4*Zh))
    for r in extra:
        p = 3*M*r//5
        W.append(5*r)
        Z.append(5*p)
        L3.append(0)
        base.extend((r, p))
    assert len(W) == len(Z) == len(L3)
    assert all(5*q == 3*M*t for q, t in zip(Z, W))
    H = sq(base)
    assert sq(W)+sq(Z) == 25*(H+1-x*x)
    c = cost(x, W, Z, L3, H, sq(W), dot(W, Z))

    def val(name, i=0, l=0):
        return readings[name, l, i]

    reports = (
        val("one", l=1)-val("a", 2)-val("b", 4),
        val("aa")+val("b"),
        val("a", 2)+val("qa", 4)-val("one", l=1),
        val("b", 4)+val("qb", 6)-val("one", l=1)+val("a", 2),
        val("aa", 4)+val("qaa", 6)-val("one", l=2),
        val("ab", 4)+val("qab", 6)-val("a", l=1)+val("aa", 2),
        val("bb", 8)+val("qbb", 10)-val("one", l=2)+2*val("a", 2, 1)-val("aa", 4),
    )
    assert sq(reports) == 0
    report = val("a")-n*M
    assert report == (a-n)*M
    return c+C*report*report+N-M, len(base), M.bit_length()


def signed_lifts():
    paths = []
    for x, n, target in ((100, 1, -20261227), (2500, 3, 0), (50000, 6, 2026)):
        start, dim, bits = table(x, n, n, (0,)*8)
        assert start < target
        coeff = 625*C*x*x+1
        q, b = divmod(target-start, coeff)
        assert q >= b
        extra = four(q-b)+four(b)
        end, _, _ = table(x, n, n, extra)
        assert end == target
        mistyped, _, _ = table(x, n, n+1, extra)
        assert mistyped > 0
        paths.append((dim, bits, end))
    return paths


if __name__ == "__main__":
    print("perturbed determinant identities", noisy())
    print("base dimension, multiplier bits, target", signed_lifts())
