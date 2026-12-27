"""Rectangular scale, signed levels and local lifts. Python 3.10+."""
from random import Random
from fractions import Fraction as F

from check_scale import four, norm

rng = Random(2715)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def outer(x, w):
    return [[z*v for v in w] for z in x]


def sample():
    return rng.randrange(-5, 6)


def evaluate(moving, n, y, t, x, w, Z, r):
    # Test P(n,a,b)=a*b^2-n.
    a, b = x[-2:]
    origin = len(x) - 2
    ia, ib = 1+origin, 2+origin
    reports = [w[i+1]-Z[i][0] for i in range(len(x))]
    reports += [w[i+1]-x[i] for i in range(len(x))]
    reports += [w[-2]-Z[origin+1][ib], w[-1]-Z[origin][-2],
                t-sum(Z[i][i+1] for i in range(len(x))),
                w[-1]-(w[1] if moving else n*w[0])]
    assert (a, b) == (x[ia-1], x[ib-1])
    s = norm(x)
    e = (x[0]-n*y)**2 if moving else 0
    h = y*t-s-e
    total = (w[0]-y)**2+norm(reports)+norm(r)
    g = (y**3+2*y*(sum(map(norm, Z))+total)
         +2*t*norm(w)-4*dot(x, [dot(row, w) for row in Z]))
    diff = sum((y*z-a*b)**2 for row, a in zip(Z, x, strict=True)
               for z, b in zip(row, w, strict=True))
    assert y*g == y**4+2*diff+2*y*y*total+2*(h+e)*norm(w)
    slope = y*y+2*(sum(map(norm, Z))+(w[0]-2*y)**2+norm(reports)+norm(r))
    assert slope == 3*y*y+2*(sum(map(norm, Z))+total)-4*y*(w[0]-y)
    return g, h


def change(x, t, y, n):
    return [x[0]-n*y, *x[1:]], t-2*n*x[0]+n*n*y


def check(moving):
    m = 2+int(moving)
    for _ in range(1500):
        n, y, t = sample(), sample(), sample()
        x = [sample() for _ in range(m)]
        w = [sample() for _ in range(m+3)]
        Z = [[sample() for _ in w] for _ in x]
        r = [sample() for _ in range(4)]
        f, h = evaluate(moving, n, y, t, x, w, Z, r)
        assert evaluate(moving, n, 0, t, x, w, Z, r)[0] % 2 == 0
        if h >= 0 and f == 1:
            assert y == w[0] == 1 and h == 0 and x[-2]*x[-1]**2 == n
            assert t == norm(x) and Z == outer(x, w) and not any(r)
        if moving:
            b = sample()
            xx, tt = change(x, t, y, n)
            assert evaluate(moving, 0, y, tt, xx, w, Z, r)[1] == h
            assert change(xx, tt, y, b) == change(x, t, y, n+b)
    for a in range(-5, 6):
        for b in range(-5, 6):
            n = a*b*b
            x = [n, a, b] if moving else [a, b]
            w = [1, *x, b*b, n]
            assert evaluate(moving, n, 1, norm(x), x, w, outer(x, w),
                            [0]*4) == (1, 0)

    x, w = [0]*m, [0]*(m+3)
    for n in range(5):
        c = n*n if moving else 0
        for q in range(2, 17):
            d = q
            while d**3 < 3+2*c*c:
                d *= q
            num = d**3-3-2*c*c
            mul = 2 if num % 2 else 1
            r = [F(v, mul*d) for v in four(num*mul**2//2)]
            assert all(d**2 % v.denominator == 0 for v in r)
            assert evaluate(moving, n, F(1, d), F(c, d), x, w,
                            outer(x, w), r) == (1, 0)


if __name__ == "__main__":
    for flag in (False, True):
        check(flag)
    print("3000 identities, 242 signed lifts, 150 localization points")
