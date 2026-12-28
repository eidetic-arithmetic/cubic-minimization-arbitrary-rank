"""Checks for the fixed-domain classification and quadratic minimization at every rank."""

from itertools import product
from math import isqrt
from random import Random

import sympy as S

from check_solver import check, sub
from one_square import classify, minimize

x, y, z, t, u, v = S.symbols("x y z t u v")


def domains():
    # Explicit examples include a nonempty hypersurface with a residue obstruction
    # at the origin, and a change of the rank and drift by affine restriction.
    yield 0, (), {}, 0, False, True, True
    yield 1, (), {}, 0, False, False, False
    yield -1, (x,), {}, 0, False, True, False
    yield x-1, (x, y), {}, 0, True, True, True
    yield 2*x-1, (x, y), {}, 0, True, True, False
    yield (x-3*y)**2+t, (x, y, t), {}, 1, True, True, True
    yield x**2+y**2-3, (x, y, t), {}, 2, False, True, False
    yield x**2+y**2-2, (x, y, t), {}, 2, False, True, True
    yield x**2+y**2-3*t+1, (x, y, t), {}, 2, True, True, True
    yield 2*(x**2+y**2-t)+1, (x, y, t), {}, 2, True, True, False
    yield (x+u)**2+(y-v)**2+z**2-t+2*v, (x, y, z, t, u, v), {}, 3, True, True, True
    q, xs = x**2+y**2-t, (x, y, t)
    yield q, xs, {"basis": [[2, 0], [0, 1], [0, 0]]}, 2, False, True, True
    yield q, xs, {"basis": [[1, 0], [1, 0], [0, 1]]}, 1, True, True, True
    yield q, xs, {"origin": [S.Rational(1, 2), 0, 0]}, 2, True, True, False
    yield q, xs, {"origin": [1, 2, 5], "basis": S.zeros(3, 0)}, 0, False, True, True


def check_domains():
    for i, (q, xs, kw, rank, height, epi, eq) in enumerate(domains(), 1):
        for equality in (False, True):
            res = classify(q, xs, equality=equality, **kw)
            nonempty = eq if equality else epi
            assert (res.rank, res.height, res.point is not None) == (rank, height, nonempty)
            assert res.decidable_with_free_coordinates == (not nonempty or not height or rank <= 1)
            if nonempty:
                n = len(xs)
                B = S.Matrix(kw.get("basis", S.eye(n)))
                p = S.Matrix(n, 1, kw.get("origin", [0]*n))
                coords = S.Matrix(len(res.point), 1, res.point)
                assert all(a.is_Integer for a in coords)
                val = sub(q, xs, p+B*coords)
                assert val == 0 if equality else val <= 0
    print(f"classifications: {2*i} including empty, dimension-zero and rank-drop cases", flush=True)


def objectives():
    q = x**2+y**2-t
    for eq in (False, True):
        yield x*t + y, q, (x, y, t), eq, -S.oo, False
        yield t+1, q, (x, y, t, u), eq, 1, False
        yield (t-3)**2, q, (x, y, t), eq, int(eq), True
        yield (2*u-t)**2 + t - x - y, q, (x, y, t, u), eq, 0, True
        yield t*(u+1)+v**2, q, (x, y, t, u, v), eq, -S.oo, False
        yield (u-v)**2 + (t-x)*v, q, (x, y, t, u, v), eq, -S.oo, False
        yield (u-v)**2 + (t-x)**2, q, (x, y, t, u, v), eq, 0, False
        yield (2*u+t)**2 - t**2, q, (x, y, t, u), eq, -S.oo, False
        yield u*v+t, q, (x, y, t, u, v), eq, -S.oo, False
        yield t**2-10*(x**2+y**2), q, (x, y, t), eq, -25, True
        yield t+u**2, x**2+y**2+z**2+1-2*t, (x, y, z, t, u), eq, 1, True
        yield -t+2*(x**2+y**2), q, (x, y, t), eq, 0 if eq else -S.oo, eq
        yield (2*u-t)**2+(x-1)**2+y**2, q, (x, y, t, u), eq, int(eq), eq
        yield (t+2)**2+u**2, q-3, (x, y, t, u), eq, 0, True
    yield u**3, 2*q+1, (x, y, t, u), True, None, True
    yield t**3+v, 4*q+2, (x, y, t, v), True, None, True


def check_objectives():
    for i, (f, q, xs, eq, target, coerce) in enumerate(objectives(), 1):
        check(minimize(f, q, xs, equality=eq), xs, f, q, target, coerce, eq)
    print(f"explicit objectives: {i} cases", flush=True)


def exhaust():
    # The centre can move by a nonintegral vector with t. Integer x,y are
    # bounded by their squares. In the linear-height case t has unit price.
    rng = Random(739)
    visited = 0
    xs = (x, y, t, u)
    for i in range(12):
        a, b, c, d = (rng.randint(-1, 1) for _ in range(4))
        h, k = rng.randint(-1, 1), rng.choice((-1, 1))
        p = 1+i % 2

        def f(X, Y, T, U):
            return ((X-a)**2 + (Y-b)**2 + (2*U+k*T+h*X+Y-c)**2
                    + (T if i % 3 == 0 else (T-d)**2))

        def q(X, Y, T, U):
            return X**2+Y**2-p*T

        bound = f(0, 0, 0, 0)
        r = isqrt(bound)
        best = [bound, bound]
        for X, Y in product(range(a-r, a+r+1), range(b-r, b+r+1)):
            for T in range((bound if i % 3 == 0 else d+r)+1):
                g = q(X, Y, T, 0)
                if g > 0:
                    continue
                rhs = c-k*T-h*X-Y
                for U in range(-((r-rhs)//2), (rhs+r)//2+1):
                    visited += 1
                    cost = f(X, Y, T, U)
                    best[0] = min(best[0], cost)
                    if g == 0:
                        best[1] = min(best[1], cost)
        X, Y = x+h*u, y-h*t
        args = (X, Y, t+X, u)
        obj, dom = f(*args), q(*args)
        for eq in (False, True):
            check(minimize(obj, dom, xs, equality=eq), xs, obj, dom, best[eq], True, eq)
    print(f"exhaustive quadratic comparisons: {2*(i+1)} minima, {visited} feasible points")


if __name__ == "__main__":
    check_domains()
    check_objectives()
    exhaust()
