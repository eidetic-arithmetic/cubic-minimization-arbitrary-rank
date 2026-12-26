"""Deterministic checks for intervals.md.  Uses only the standard library."""

from itertools import product
from math import comb
from random import Random


def evaluate(a, x):
    y = 0
    for v in reversed(a):
        y = x * y + v
    return y


def multiply(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def remainder(a, d):
    a = a[:]
    assert d[-1] == 1
    while len(a) >= len(d):
        n, q = len(a) - len(d), a[-1]
        for i, b in enumerate(d):
            a[n + i] -= q * b
        assert a[-1] == 0
        a.pop()
    return a


def power_remainder(exponent, d):
    a = remainder([1], d)
    b = remainder([0, 1], d)
    while exponent:
        if exponent % 2:
            a = remainder(multiply(a, b), d)
        b = remainder(multiply(b, b), d)
        exponent //= 2
    return a


def check_powers():
    rng = Random(941)
    factors = ([0, 1], [-1, 1], [1, 1], [1, 0, 1], [1, -1, 1], [1, 1, 1])
    for _ in range(720):
        polynomial = [1]
        for _ in range(rng.randrange(8)):
            polynomial = multiply(polynomial, rng.choice(factors))
        d = len(polynomial) - 1
        K, s, c = rng.randrange(4097), rng.randrange(1, 19), rng.randrange(1, 57)
        S = 2**s
        rem = power_remainder(K, polynomial)
        assert max(map(abs, rem), default=0) <= 1 + 2**d * comb(K + d, d)
        D = evaluate(polynomial, S)
        correction, residue = divmod(S**K - evaluate(rem, S), D)
        assert residue == 0
        P = evaluate(rem, S) + correction % c * D
        r = rng.randrange(s)
        assert ((1 << (s * K + r)) - (1 << r) * P) % (c * D) == 0
    # A binary exponent enormous enough that forming X^K is infeasible.
    K = 2**256 + 37
    assert power_remainder(K, [1, -2, 1]) == [1 - K, K]
    return 721


def split_leq(low, high, T, rhs):
    assert abs(low) < T
    q, r = divmod(rhs, T)
    e = -int(low < 0)
    return high + e < q or (high + e == q and low <= r + T * e)


def check_comparisons():
    tested = 0
    for T in (2, 4, 8, 16):
        for low, high, rhs in product(range(1 - T, T), range(-4, 5), range(-5 * T, 5 * T)):
            assert split_leq(low, high, T, rhs) == (low + T * high <= rhs)
            tested += 1
    return tested


def check_intervals():
    """Eliminate both digits for determinant S-1 and compare with brute force."""
    tested = 0
    for s in (2, 3):
        S = 1 << s
        for L in range(2 * s + 1, 2 * s + 5):
            T = 1 << L
            # G=[[S,1],[1,1]], adj(G)=[[1,-1],[-1,S]]
            for a, b in product(range(-1, 3), repeat=2):
                for u, v in product(range(-2, 3), repeat=2):
                    # Gz = w + T h with small signed h.
                    w = (a + 1, b + 1)
                    h = (u, v)
                    low = (w[0] - w[1], -w[0] + S * w[1])
                    high = (h[0] - h[1], -h[0] + S * h[1])
                    D = S - 1
                    P = 1 << (L % s)
                    ok = all((lo + P * hi) % D == 0
                             and split_leq(-lo, -hi, T, 0)
                             and split_leq(lo, hi, T, D * (T - 1))
                             for lo, hi in zip(low, high))
                    rhs = (w[0] + T * u, w[1] + T * v)
                    brute = any(0 <= rhs[1] - z < T and S * z + rhs[1] - z == rhs[0]
                                for z in range(T))
                    assert ok == brute
                    tested += 1
    return tested


def check_cuts():
    rng = Random(10271)
    tested = 0
    for _ in range(1100):
        s = rng.randint(1, 14)
        n, m = rng.randint(1, 7), rng.randint(1, 6)
        starts = [rng.randint(0, 6 * s) for _ in range(n)]
        widths = [rng.randint(1, 5 * s) for _ in range(n)]
        ends = [a + b for a, b in zip(starts, widths)]
        variables = [rng.getrandbits(w) for w in widths]
        cuts = sorted(set([0] + starts + ends))
        rows = [[rng.randint(-3, 3) * 2**(rng.randrange(3) * s) for _ in range(n)]
                for _ in range(m)]
        for row in rows:
            expected = sum(a * x * (1 << v) for a, x, v in zip(row, variables, starts))
            rhs = expected + rng.choice((0, 0, 0, -1, 1, 1 << ends[0]))
            carry = 0
            ok = True
            for i, j in zip(cuts, cuts[1:]):
                M = 1 << (j - i)
                y = sum(a * ((x >> (i - v)) % M)
                        for a, x, v, e in zip(row, variables, starts, ends)
                        if v <= i and j <= e)
                carry, rem = divmod(carry + y - ((rhs >> i) % M), M)
                if rem:
                    ok = False
                    break
                assert abs(carry) <= 1 + sum(map(abs, row))
                assert (i + ((j - i) % s)) % s == j % s
            ok &= carry == rhs >> cuts[-1]
            assert ok == (rhs == expected)
            tested += 1
    return tested


if __name__ == "__main__":
    print(check_powers(), "polynomial remainders")
    print(check_comparisons(), "signed comparisons")
    print(check_intervals(), "eliminations against enumeration")
    print(check_cuts(), "carry systems")
