"""Small exact checks for fixed-prime.md. Standard Python 3."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod


def denominator_relations():
    fractions = [F(k, q) for q in range(1, 15) for k in range(q) if gcd(k, q) == 1]
    sums = defaultdict(list)
    for a, b in product(fractions, repeat=2):
        sums[a+b].append((a.denominator, b.denominator))
    tuples = {x+y for pairs in sums.values() for x, y in product(pairs, repeat=2)}
    projections = [set() for _ in range(4)]
    subsets = [s for s in range(1, 16) if bin(s).count("1") >= 2]
    assert len(subsets) == 11
    for q in tuples:
        factors = dict.fromkeys(subsets, 1)
        for p in (2, 3, 5, 7, 11, 13):
            power = p
            while power <= max(q):
                mask = sum((1 << i) for i in range(4) if q[i] % power == 0)
                if mask:
                    # A single occurrence of this power would raise KeyError.
                    factors[mask] *= p
                power *= p
        for i in range(4):
            pieces = tuple(factors[mask] for mask in subsets if mask & (1 << i))
            assert len(pieces) == 7 and prod(pieces) == q[i]
            projections[i].add(pieces)
    assert len(tuples)**2 <= prod(map(len, projections))
    print("Reduced fractions, additive denominator tuples:", len(fractions), len(tuples))


def collinear_test():
    for q in range(1, 301):
        # Divide a pair of numerators by the inverse of the first.
        # Look for a short nonzero combination of 1,t modulo q.
        limit = isqrt(q-1) + 1
        for t in range(q):
            if gcd(t, q) == 1:
                assert any(min((k*t) % q, (-k*t) % q) <= limit
                           for k in range(1, limit+1))
    print("Short combinations tested through denominator 300.")


def exponents():
    n, beta = 6, F(1, 2)
    e = (n-1)*beta - 1
    cap = min(F(1, 8), F(1, n+2), (1+beta)/(n*e))/e
    assert cap == F(1, 12) > F(2, 45)
    for gap in (F(1, 240), F(1, 24000), F(1, 2400000)):
        u = e*(cap-gap)
        b = min((1-u)/(n+1), ((1+beta)/e-u)/(n-1))
        sigma = (2*u + min(F(1, 4), 2*b))/2
        eta = gap/100
        assert 4*sigma < 1 and sigma/2+eta < b
        assert u-sigma/2+n*eta+eta/3 < 0
        assert (u-b)/2+(n+1)*eta/2+eta/3 < 0
        for log_p, log_q in ((0, 0), (sigma, 0), (sigma, sigma)):
            assert log_q/2+(log_p-log_q)/(n+1)+eta < b
    print("Rank-six tail through every exponent below 4 +", cap)


if __name__ == "__main__":
    denominator_relations()
    collinear_test()
    exponents()
