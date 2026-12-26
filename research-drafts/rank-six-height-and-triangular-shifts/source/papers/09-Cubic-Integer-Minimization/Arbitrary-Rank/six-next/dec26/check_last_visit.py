"""Symbolic checks and a finite test of the two denominator conventions."""

from fractions import Fraction
from math import gcd
from sympy import Matrix, Rational, expand, Poly, symbols, zeros, simplify


def triangle():
    t = symbols("T")
    u = symbols("u0:6")
    # In order h, x/a, z/a^2, y/b, v/b^2, w/(ab).
    offsets = (0, -5, -4, -1, -2, -3)
    c = [t + Rational(z, 6) + y for z, y in zip(offsets, u)]
    c[0] -= 1
    f = -3*(t + u[0])/4
    mat = zeros(6)
    for triple in [(0, 1, 2), (2, 5, 4), (4, 3, 0)]:
        r, s, v = [c[i] for i in triple]
        f += r**3+s**3+v**3-3*r*s*v
        c[0] = t + u[0]
        for i in triple:
            for j in triple:
                mat[i, j] += 3 if i == j else -Rational(3, 2)
    f = Poly(expand(f), t)
    assert f.degree() == 1
    assert f.nth(0).subs(dict.fromkeys(u, 0)) == -Rational(3, 8)
    assert expand(f.nth(1) - (Matrix(u).T*mat*Matrix(u))[0]) == 0
    assert mat[1:, 1:].det() == Rational(6561, 16)
    assert Rational(81, 4) / 6 == Rational(27, 8)
    assert Rational(8, 15)*8/27 == Rational(64, 405)


def exponents():
    n, b = symbols("n beta")
    e = (n-1)*b-1
    assert simplify(1 - n*b/e + (1+b)/e) == 0
    assert simplify(1 - (n-1)*b/e + 1/e) == 0
    exponent = e.subs({n: 6, b: Rational(1, 2)})
    assert 6/exponent == 4 and 7/exponent == Rational(14, 3)
    assert 4*exponent + (2-exponent)*7/exponent == Rational(25, 3)


def denominators():
    # Each grid point occurs on exactly the grids divisible by its least denominator.
    # Test inversion from the largest visits on exact grids to all grid maxima.
    exact, all_grids = {}, {}
    for m in range(1, 50):
        for h in range(2*m, 15*m):
            t = Fraction(h, m)
            for y in range(h, 2*h + 1):
                if abs(5*y - 7*h - 2*m) * h**2 > 4*m**3:
                    continue
                all_grids[m] = max(t, all_grids.get(m, 0))
                if gcd(m, h, y) == 1:
                    exact[m] = max(t, exact.get(m, 0))
        assert all_grids.get(m, 0) == max(exact.get(d, 0)
                                         for d in range(1, m+1) if m % d == 0)
    assert any(exact.get(m, 0) < t for m, t in all_grids.items())


if __name__ == "__main__":
    triangle()
    exponents()
    denominators()
    print("Triangle, volume factor, moment exponents and exact grid maxima checked.")
