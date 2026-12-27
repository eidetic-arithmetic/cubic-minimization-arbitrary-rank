"""Finite checks for scale.md, with a toy single-fold input u = 2."""
from math import isqrt
from random import Random


def norm(v):
    return sum(x*x for x in v)


def outer(v):
    return [[x*y for y in v] for x in v]


def readings(v, y, t, Y, r, n):
    u, c, e, d, ui, ci = v
    s = norm(v)
    residuals = [e, ui-u+Y[0][2], ci-c+Y[1][2], d, ui-2*ci]
    f = y*(y*y+t*t+sum(map(norm, Y))+norm(residuals)+norm(r))
    f -= 2*sum(x*a*z for row, x in zip(Y, v, strict=True)
               for a, z in zip(row, v, strict=True))
    error = (u-n*y)**2+(c-y)**2
    h = y*t-s-error
    table = sum((y*a-x*z)**2 for row, x in zip(Y, v, strict=True)
                for a, z in zip(row, v, strict=True))
    assert y*f == (y**4+table+y*y*(norm(residuals)+norm(r))
                   +(error+h)*(2*s+error+h))
    if f == 1 and h >= 0:
        assert y == 1 and h == 0 and n == 2 and t == s and Y == outer(v)
        assert v == [2, 1, 0, 0, 2, 1] and not any(r)
    return f, h


def change(v, y, t, n):
    return [v[0]-n*y, *v[1:]], y, t-2*n*v[0]+n*n*y


def samples():
    rng = Random(1649)
    def draw():
        return rng.randrange(-8, 9)
    for _ in range(2500):
        v = [draw() for _ in range(6)]
        Y = [[draw() for _ in v] for _ in v]
        for i in range(6):
            for j in range(i):
                Y[i][j] = Y[j][i]
        r = [draw() for _ in range(4)]
        y, t, m, n = draw(), draw(), draw(), draw()
        f, h = readings(v, y, t, Y, r, n)
        new = change(v, y, t, n)
        assert change(*new, m) == change(v, y, t, m+n)
        assert readings(*new, Y, r, 0)[1] == h
        assert readings([-x for x in v], -y, -t, [[-x for x in row] for row in Y],
                        [-x for x in r], n) == (-f, h)
    v = [2, 1, 0, 0, 2, 1]
    assert readings(v, 1, norm(v), outer(v), [0]*4, 2) == (1, 0)
    return 2500


def four(k):
    pairs = {}
    for i in range(isqrt(k)+1):
        for j in range(isqrt(k-i*i)+1):
            a = i*i+j*j
            pairs[a] = [i, j]
            if k-a in pairs:
                return pairs[a]+pairs[k-a]
    raise AssertionError(k)


def local():
    count = 0
    v = [0]*6
    for n in range(7):
        for q in range(2, 9):
            den = q
            while den**3 < 1+(1+n*n)**2:
                den *= q
            r = four(den**3-1-(1+n*n)**2)
            assert readings(v, 1, 1+n*n, outer(v), r, n) == (den**3, 0)
            count += 1
        f, h = readings(v, 1, 1+n*n, outer(v), [1, 1, 0, 0], n)
        assert (f % 3, h) == (1, 0)
    return count


def lower():
    count = 0
    for n in range(6):
        for h in range(-8, 1):
            for g in range(-12 if h < 0 else 2, 13):
                d = 0
                while True:
                    v = [n, 1, 1, d, 0, 0]
                    t = norm(v)+h
                    base = 2+d*d+2*norm(v)*h+h*h
                    if base <= g:
                        break
                    d += 1
                assert readings(v, 1, t, outer(v), four(g-base), n) == (g, h)
                count += 1
    return count


if __name__ == "__main__":
    print("Scale, orbit and reflection samples:", samples())
    print("Localized witnesses:", local())
    print("Lower half-plane and axis witnesses:", lower())
