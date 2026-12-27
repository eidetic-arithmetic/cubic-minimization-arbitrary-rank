"""Finite arithmetic for small-minor-jets.md. Uses the Python standard library."""

from fractions import Fraction
from itertools import combinations
from math import comb


def rank(rows):
    """Integer elimination without division."""
    a = [list(row) for row in rows]
    piv = 0
    for j in range(5):
        hit = next((i for i in range(piv, len(a)) if a[i][j]), None)
        if hit is None:
            continue
        a[piv], a[hit] = a[hit], a[piv]
        for i in range(piv + 1, len(a)):
            a[i] = [a[piv][j]*x - a[i][j]*y for x, y in zip(a[i], a[piv])]
        piv += 1
    return piv


def readings():
    # Normalized entries t + offset/6 + error/H. Exponents record the
    # factors a^i b^j in the actual integer entries.
    data = {
        "t": (0, 0, 0), "m": (0, 0, -3), "n": (0, 0, 3),
        "X": (1, 0, -2), "Z": (2, 0, -1),
        "Y": (0, 1, 2), "V": (0, 2, 1), "W": (1, 1, 0),
    }
    minors = [
        ("XZ", 2, "mt"), ("YV", 3, "nt"),
        ("XX", 1, "mZ"), ("ZZ", 2, "tX"),
        ("YY", 1, "nV"), ("VV", 3, "tY"),
        ("XY", 1, "tW"), ("ZW", 2, "mY"),
        ("VW", 3, "nX"), ("WW", 1, "ZV"),
    ]
    rows = []
    for first, multiplier, second in minors:
        delta = [sum(data[c][j] for c in first) -
                 sum(data[c][j] for c in second) for j in range(3)]
        i, j, shift = delta
        assert i % 3 == j % 3 == shift == 0
        assert 2**(i//3) * 3**(j//3) == multiplier
        rows.append(tuple(first.count(c) - second.count(c) for c in "XZYVW"))
    return rows


def count(d, weight, extra=0):
    """Level dimension and jet conditions for weights (weight, 3, 3, 3, 3)."""
    n = comb(d+6, 6) - comb(d+3, 6)
    budget = 2*d + extra
    total = 0
    for j in range(3):
        for i in range((budget-2*j)//weight + 1):
            total += comb((budget-2*j-i*weight)//3 + 4, 4)
    return n, 9*total


def main():
    rows = readings()
    assert rank([rows[i] for i in (0, 1, 6)]) == 3
    largest = [0]*6
    basis_count = 0
    for n in range(1, 11):
        for sub in combinations(rows, n):
            r = rank(sub)
            largest[r] = max(largest[r], n)
            if r == n == 5:
                basis_count += 1
    assert largest == [0, 1, 3, 5, 7, 10]
    assert basis_count == 137
    # Bound 3(2r-1)((32/27)^(1/r)-1) by disjoint rational intervals.
    for r, lower in enumerate((555555, 797958, 874010, 911184), 1):
        den = 3*(2*r-1)*10**6
        lo, hi = Fraction(lower, den), Fraction(lower+1, den)
        assert (1+lo)**r < Fraction(32, 27) < (1+hi)**r
    assert 3**4 * (3+Fraction(5, 9)) == 288
    assert 9*2**5 == 288
    for q, u, beta in [(3, Fraction(1, 4), Fraction(87, 100)),
                       (4, Fraction(3, 8), Fraction(51, 100))]:
        # Complement of the integral in (6), in its binomial form.
        good = sum(comb(5, j)*u**j*(1-u)**(5-j) for j in range(q))
        assert Fraction(32, 27)*(1-beta*u/4)**5 < good
    # Combining J of size H^(3/5) with the four-way gcd of size H^(1/4).
    u = beta = Fraction(1, 4)
    mixed = 9*(2-beta*u/2)**5 / (3**4 * (3+Fraction(2, 5)))
    assert mixed < 1-5*u**4+4*u**5
    assert count(92, Fraction(15, 4)) == (183510607, 183441726)
    assert count(50, Fraction(4)) == (9510956, 9499788)
    assert count(113, Fraction(4), 3) == (502902659, 502869114)
    print("1023 subsets, 137 bases, rank bounds", largest[1:])
    print("Degree 92 kernel dimension at least", 183510607-183441726)


if __name__ == "__main__":
    main()
