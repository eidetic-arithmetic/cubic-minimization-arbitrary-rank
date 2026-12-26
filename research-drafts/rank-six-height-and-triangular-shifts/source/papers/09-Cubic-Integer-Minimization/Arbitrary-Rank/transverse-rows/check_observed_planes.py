"""Finite checks of the local change of charts and derivative gain."""
from fractions import Fraction as F
from itertools import product
from math import gcd


def valuation(value, p):
    assert value
    value = F(value)
    a, b = abs(value.numerator), value.denominator
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    while b % p == 0:
        b //= p
        v -= 1
    return v


def tangent_order(z, dz, powers, p):
    # Minimum valuation of the scaled projective derivative on a largest chart.
    support = [i for i, x in enumerate(z) if x]
    chart_orders = {i: valuation(z[i], p)+powers[i] for i in support}
    best = min(chart_orders.values())
    result = []
    for j in support:
        if chart_orders[j] != best:
            continue
        orders = []
        for i in range(len(z)):
            numerator = dz[i]*z[j] - dz[j]*z[i]
            if numerator:
                orders.append(valuation(numerator, p)-2*valuation(z[j], p)
                              + powers[i]-powers[j])
        result.append(min(orders, default=float("inf")))
    assert len(set(result)) == 1
    return result[0]


def test_pivots():
    counts = [0, 0]
    expanded = 0
    for p in (2, 3, 5):
        for z in ((1, p, p**2), (p**2, 2*p, 1), (p, 1, 0), (1, p, 1+p)):
            assert gcd(*z) == 1
            nz = [i for i in range(3) if z[i]]
            for vec in ((2, 3, 5), (p, 1, 0), (1, p**2, -1)):
                dz = tuple(y if x else 0 for x, y in zip(z, vec))
                before = tangent_order(z, dz, (0,)*3, p)
                for powers in product(range(-2, 3), repeat=3):
                    first = min(powers[i] for i in nz)
                    charged = all(z[i] % p == 0 for i in nz if powers[i] == first)
                    assert charged == (min(valuation(z[i], p)+powers[i]
                                           for i in nz) > first)
                    after = tangent_order(z, dz, powers, p)
                    counts[charged] += 1
                    if after < before:
                        assert charged
                        expanded += 1
    assert min(counts) > 0 and expanded > 0
    # Without the vanishing of derivatives on missing coordinates, (6) fails.
    z = (1, 1, 0)
    dz = (0, 1, 1)
    assert tangent_order(z, dz, (0, 0, -1), 3) < tangent_order(z, dz, (0,)*3, 3)
    return counts, expanded


def test_recovery():
    for p in (7, 11, 13):
        for d in range(2, 7):
            # A reference denominator only. At x=1/p take u=1+x^(-d).
            # Use Q(T)=T-1 from P(T,Z)=T-1-Z^d with Z=1/x.
            x = F(1, p)
            u = 1+x**(-d)
            J = -d*x**(-d-1)
            assert valuation(J, p) > 0
            assert valuation(J/(u-1), p) == valuation(J, p)-d
            # A denominator of the ordinary derivative. At x=p^d take u=x^(1/d).
            # P(T,Z)=d*T^(d-1)-Z. The penultimate derivative is a unit times T.
            u = F(p)
            J = 1/(d*u**(d-1))
            assert valuation(J, p) < 0 and d*u**(d-1) == 1/J
            assert valuation(J/u, p) == valuation(J, p)-1
            # Include an unchanged integral second slot, a unit or a nonunit.
            for v in (1, p, p**2):
                assert valuation(J/(u*v), p) <= valuation(J, p)-1


if __name__ == "__main__":
    counts, expanded = test_pivots()
    test_recovery()
    print(f"uncharged {counts[0]}, charged {counts[1]}, expanded {expanded}")
    print("ordinary and reference denominator checks passed")
