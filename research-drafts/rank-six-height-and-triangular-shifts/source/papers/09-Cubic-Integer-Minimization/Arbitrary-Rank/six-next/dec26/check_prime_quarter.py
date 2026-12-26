"""Finite checks for prime-quarter.md and prime-quarter-projections.md. Uses only the Python standard library."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import floor, gcd


def energy_check(r):
    freqs = [F(a, q) for q in range(2, 8) for a in range(1, q)
             if gcd(a, q) == 1 and a in (1, 2, 3)]
    counts = Counter(x.denominator for x in freqs)
    assert len(set(counts.values())) > 1
    sums = Counter(sum(t) for t in product(freqs, repeat=r))
    energy = sum(v*v for v in sums.values())
    assert energy * len(sums) >= len(freqs)**(2*r)
    dens = list(counts)
    valuations = {}
    for d in dens:
        valuations[d] = {p**j for p in (2, 3, 5, 7)
                         for j in range(1, 4) if d % (p**j) == 0}
    projection = set()
    factors = set()
    weight = 0
    for den in product(dens, repeat=2*r):
        powers = {}
        for i, q in enumerate(den):
            for a in valuations[q]:
                powers[a] = powers.get(a, 0) | (1 << i)
        if any(mask & (mask-1) == 0 for mask in powers.values()):
            continue
        factors.add(tuple(sorted(powers.items())))
        projection.add(tuple(sorted((a, m) for a, m in powers.items() if m & 1)))
        # The final frequency is determined by the preceding ones.
        combos = 1
        for q in den[:-1]:
            combos *= counts[q]
        weight += combos
    assert energy <= weight
    assert len(factors) <= len(projection)**r
    print(r, "summands,", energy, "equal sums,", len(factors), "possible encoded tuples")


def exponent_check(n, beta):
    e = (n - 1) * beta - 1
    assert e > 0
    cap = min(F(1, 4), n * (1 + beta) / ((2*n - 1) * e))
    for reduction in (F(99, 100), F(999999, 1000000)):
        u = cap * reduction
        b = min((1-u)/(n+1), ((1+beta)/e-u)/(n-1))
        assert n*b > u
        sigma = (u+F(1, 4))/2
        lam = (4*sigma + 1)/2
        assert u < sigma < lam/4 < F(1, 4)
        for i in range(1, 201):
            p = sigma*i/200
            r = floor(lam / (2*p))
            assert r >= 2 and 2*r*p < 1
            assert (u - (r+1)*p/2)/r < 0
            for j in range(1, n+2):
                assert min(j*u/n, p-j*b) <= p/2
    return cap/e


def projection_check():
    for n in range(2, 31):
        x = F(1, 4*n)
        for d in range(1, n):
            h = n - d
            for w in [F(1, 100), F(1, 2), F(99999, 100000)]:
                g = w*x
                s = (n*x + d*g)/h
                a = (1-h*s)/(h+1)
                assert a > x
                gap = (1+w)*a - (1-w)*s - 2*w*x
                assert 4*n*(h+1)*gap == (
                    2*n - F(n, h) + (2*n-1)*w + F(d, h)*w*w)
                assert gap > 0
                for ell in range(1, h+2):
                    # Both comparisons are linear in t. Test around each crossing.
                    c = floor(ell*(a-x)/(x-g))
                    for t in (0, min(d, c), min(d, c+1), d):
                        assert min((t+ell)*x, ell*s-t*g) <= t*g+ell*a
    assert F(7, 23)*27 - 8 == F(5, 23) < F(1, 4)
    print("Verified the quotient factors and the rank-eight obstruction.")


if __name__ == "__main__":
    projection_check()
    for r in (2, 3):
        energy_check(r)
    for n, beta in [(2, F(3)), (5, F(2)), (12, F(1)), (17, F(3, 4))]:
        exponent_check(n, beta)
    assert 4 + exponent_check(6, F(1, 2)) == F(25, 6)
    print("Verified the multiplicity and energy exponents, and rank six through 25/6.")
