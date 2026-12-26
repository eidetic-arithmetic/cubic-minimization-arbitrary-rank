"""Finite exact checks for typical.md, including joint deletions rather than a product of single-label probabilities."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd
from sympy import Matrix, symbols, eye


def lattice():
    h, e, m = symbols("H E M", nonzero=True)
    for n in range(2, 9):
        p = Matrix(symbols("p1:" + str(n)))
        a = Matrix(symbols("a1:" + str(n)))
        mat = eye(n+1)
        mat[0, 0] = 1/m
        mat[1, 1] = 1/h
        mat[2:, 1], mat[2:, 0] = -p/e, -a/e
        mat[2:, 2:] = eye(n-1)/e
        assert mat.det() == 1/(m*h*e**(n-1))
        assert mat[1:, 1:].det() == 1/(h*e**(n-1))


def residue():
    points = [(0, 0), (2, -1), (1, -1), (0, 2)]
    mod = 6
    histogram = {}
    for m, x, y in product(range(mod), repeat=3):
        mask = tuple(gcd(mod, m, x+i, y+j) == 1 for i, j in points)
        histogram[mask] = histogram.get(mask, 0) + 1
    crt = {}
    for entries in product(product(range(2), repeat=3), product(range(3), repeat=3)):
        mask = tuple(all(m or (x+i) % p or (y+j) % p
                         for p, (m, x, y) in zip([2, 3], entries)) for i, j in points)
        crt[mask] = crt.get(mask, 0) + 1
    assert crt == histogram
    single = Fraction(7, 8)*Fraction(26, 27)
    for i in range(len(points)):
        assert sum(v for k, v in crt.items() if k[i]) == single*mod**3
    assert sum(v for k, v in crt.items() if k[0] and k[1]) != single**2 * mod**3


def band():
    # Values on the 16 subsets of a four-element label set.
    value = tuple(int(i > 0) for i in range(16))
    for masks in product([0, 1, 6, 8, 9, 15], repeat=4):
        def remove(g, mask):
            return tuple(g[i & ~mask] for i in range(16))
        full = value
        for v in masks:
            full = remove(full, v)
        series = list(value)
        for k in range(5):
            if k:
                for subset in combinations(masks, k):
                    g = value
                    for v in subset:
                        g = tuple(x-y for x, y in zip(remove(g, v), g))
                    series = [x+y for x, y in zip(series, g)]
            assert series[0] == 0
            error = max(abs(x-y) for x, y in zip(series, full))
            assert error <= 2**(k+1)*comb(sum(v != 0 for v in masks), k+1)


if __name__ == "__main__":
    lattice()
    residue()
    band()
    print("Both lattices, common residue deletions and truncated operators checked.")
