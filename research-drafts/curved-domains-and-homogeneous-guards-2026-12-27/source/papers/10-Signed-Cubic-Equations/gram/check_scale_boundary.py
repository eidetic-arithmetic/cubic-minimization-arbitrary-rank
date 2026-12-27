"""Exact examples for scale-boundary.md, including the irrational ray."""
from itertools import product
from random import Random

rng = Random(271640)


def mm(x, y):
    rows = tuple(zip(*y))
    return tuple(tuple(sum(a*b for a, b in zip(r, s)) for s in rows) for r in x)


def mv(x, v):
    return tuple(sum(a*b for a, b in zip(r, v)) for r in x)


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def det(x):
    if not x:
        return 1
    return sum((-1)**j * a * det(tuple(row[:j]+row[j+1:] for row in x[1:]))
               for j, a in enumerate(x[0]))


def mod(x, m):
    return tuple(tuple(a % m for a in r) for r in x)


def pull(x, a):
    return mm(mm(tuple(zip(*x)), a), x)


def f(z):
    a, b, c, d, y = z
    return 2*a*b+2*c*c+d*d+y*y, 2*a*a+b*b+4*c*d, y


def irrational_orbits():
    # Last coordinate is a prescribed linear reading. B is doubled.
    A = ((0, 1, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 2, 0, 0),
         (0, 0, 0, 1, 0), (0, 0, 0, 0, 1))
    B = ((2, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 0, 2, 0),
         (0, 0, 2, 0, 0), (0, 0, 0, 0, 0))
    U = ((3, -2, 4, -2, 0), (-4, 3, -4, 4, 0), (2, -2, 3, -2, 0),
         (-4, 2, -4, 3, 0), (0, 0, 0, 0, 1))
    assert det(U) == 1 and pull(U, A) == A and pull(U, B) == B
    power = identity(5)
    old = 0
    for _ in range(250):
        v = mv(power, (0, 0, 0, 1, 0))
        assert f(v) == (1, 0, 0)
        assert max(map(abs, v)) > old
        old = max(map(abs, v))
        power = mm(power, U)

    # Identify endpoint records modulo a progression and recover short
    # representatives for vectors moved by long products of isometries.
    changes = 0
    for m in (2, 3, 4, 5, 7):
        short = {}
        power = identity(5)
        while mod(power, m) not in short:
            short[mod(power, m)] = power
            power = mm(power, U)
        assert mod(power, m) == mod(identity(5), m)
        for _ in range(120):
            shift = [list(r) for r in identity(5)]
            i, j = rng.sample(range(5), 2)
            shift[i][j] = rng.randint(-5, 5)
            shift = tuple(tuple(r) for r in shift)
            V = mm(power, shift)
            S = mm(short[mod(power, m)], shift)
            assert pull(V, A) == pull(S, A) and pull(V, B) == pull(S, B)
            assert V[-1] == S[-1] and mod(V, m) == mod(S, m)
            z = tuple(rng.randint(-10, 10) for _ in range(5))
            x, y = mv(V, z), mv(S, z)
            assert f(x) == f(y)
            assert all((a-b) % m == 0 for a, b in zip(x, y))
            changes += 1
            power = mm(power, U)
    return old.bit_length(), changes


def pencil():
    # Check slope separation, singular conjugate kernels, and a null boost.
    count = 0
    for d in (2, 3, 5, 6, 7, 10, 11):
        # Pairs represent x+y sqrt(d).
        def mul(v, w):
            x, y = v
            z, h = w
            return x*z+d*y*h, x*h+y*z

        def add(*vs):
            return tuple(map(sum, zip(*vs)))

        for a, c in product(range(-8, 9), repeat=2):
            b, e = (0, -a), (0, -c)
            A = add(mul((2*a, 0), b), (d*c*c, 0), mul(e, e))
            dB = add((d*a*a, 0), mul(b, b), mul((2*d*c, 0), e))
            assert add(mul((d, 0), A), mul((0, 1), dB)) == (0, 0)
            assert dB == (2*d*a*a, -2*d*c*c)
            count += 1
    for _ in range(1200):
        p, q = rng.randint(1, 100), rng.randint(1, 100)
        lam = rng.randint(-100, 100)
        first = lam*p+rng.randint(0, 100)
        second = -lam*q+rng.randint(0, 100)
        assert p*second+q*first >= 0
        s, t = rng.randint(-100, 100), rng.randint(-100, 100)
        # Hyperbolic rotation [[5,-3],[-3,5]]/4.
        assert (5*s-3*t)**2-(5*t-3*s)**2 == 16*(s*s-t*t)
    return count


def parabolic():
    # Q = y t - x^2 and yF = y^4 + (y a - x w)^2 + Q w^2.
    points = []
    cnt = 0
    for y, t, x, a, w in product(range(-3, 4), repeat=5):
        F = y**3+y*a*a-2*x*a*w+t*w*w
        Q = y*t-x*x
        assert y*F == y**4+(y*a-x*w)**2+Q*w*w
        if Q < 0:
            continue
        if y == 0:
            assert x == 0 and F == t*w*w
            if F:
                assert F % t == 0
        else:
            assert y*F > 0 and abs(y)**3 <= abs(F)
        points.append((y, F, Q))
        cnt += 1
    checks = 0
    for boundary in (False, True):
        for target in range(-80, 81):
            if not target:
                continue
            t = abs(target)
            direct = any(F == target for y, F, Q in points if Q == 0 or not boundary)
            by_min = False
            groups = {}
            for y, F, Q in points:
                if boundary and Q != 0:
                    continue
                if not y:
                    by_min |= F == target
                elif y*target > 0 and abs(y)**3 <= t and abs(F) % (t+1) == t:
                    groups[y] = min(groups.get(y, abs(F)), abs(F))
            by_min |= any(v <= t for v in groups.values())
            assert direct == by_min
            checks += 1
    return cnt, checks


if __name__ == "__main__":
    print("irrational orbit bits, saved-basis substitutions", irrational_orbits())
    print("irrational kernel checks", pencil())
    print("feasible parabolic points, level decisions", parabolic())
