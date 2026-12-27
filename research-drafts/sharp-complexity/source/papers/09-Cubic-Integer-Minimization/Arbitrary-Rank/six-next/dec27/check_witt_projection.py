"""Exact checks for witt-projection.md, using only the standard library."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb


def plus(f, g, p):
    result = f.copy()
    for k, c in g.items():
        d = (result.get(k, 0) + c) % p
        if d:
            result[k] = d
        else:
            result.pop(k, None)
    return result


def times(f, g, p):
    result = {}
    for a, b in f.items():
        for c, d in g.items():
            key = tuple(i + j for i, j in zip(a, c))
            result[key] = (result.get(key, 0) + b*d) % p
    return {k: c for k, c in result.items() if c}


def partial(f, i, p):
    g = {}
    for a, b in f.items():
        if a[i] % p:
            key = list(a)
            key[i] -= 1
            g[tuple(key)] = (b*a[i]) % p
    return g


def power(f, n, p):
    g = {(0, 0, 0, 0): 1}
    for _ in range(n):
        g = times(g, f, p)
    return g


def pcurvature():
    # Independent x0, y0, x1, y1 and length-two invariant derivations.
    xs = [{tuple(int(i == j) for i in range(4)): 1} for j in range(4)]
    count = 0
    for p in [2, 3, 5, 7]:
        def down(f, i):
            value = times(power(xs[i], p-1, p), partial(f, i+2, p), p)
            return plus(partial(f, i, p), {a: -b for a, b in value.items()}, p)
        for i, j in [(0, 1), (2, 3), (1, 2), (3, 0)]:
            coeff = [plus(xs[i], xs[(j+1) % 4], p), xs[j]]

            def deriv(f):
                return plus(*(times(coeff[k], down(f, k), p) for k in [0, 1]), p)

            def iterate(f):
                for _ in range(p):
                    f = deriv(f)
                return f

            for k in [0, 1]:
                # Residual coefficient in D_{k,1} after removing D_{k,0}.
                residual = plus(iterate(xs[k+2]),
                                times(iterate(xs[k]), power(xs[k], p-1, p), p), p)
                assert residual == power(coeff[k], p, p)
                count += 1
    return count


def flags():
    # All pairs of cumulative rank profiles in small dimensions.
    count = 0
    strict = 0
    for n in range(1, 5):
        for ell in range(1, 5):
            profiles = list(product(range(n+1), repeat=ell))
            for a in profiles:
                codim = sum(a)
                if not 0 < codim <= ell * a[0]:
                    continue
                for j in profiles:
                    if codim != sum(j):
                        continue
                    margins = [sum(a[:i+1])-sum(j[:i+1]) for i in range(ell)]
                    if min(margins) < 0:
                        continue
                    gap = sum(k*(j[k]-a[k]) for k in range(ell))
                    assert gap == sum(margins) >= a[0]-j[0]
                    assert codim - ell * gap <= ell*j[0]
                    if j[0] == 0:
                        assert gap > 0
                        strict += 1
                    count += 1
    return count, strict


def hilbert():
    count = 0
    # Includes fractional B and all candidate positive codimensions.
    for n, ell, factor in product(range(1, 10), range(1, 5),
                                   [Fraction(5, 4), Fraction(3, 2), Fraction(10)]):
        bnd = ((n*ell)**2 * factor)**ell
        k = int(n*bnd) + 1
        for b in range(1, n+1):
            assert comb(k+n, n) > bnd**b * comb(k+n-b, n-b)
            count += 1
    return count


def orbit():
    # Check injectivity for separated speeds and exhibit short collisions.
    count = 0
    for n, k in product(range(2, 6), range(1, 9)):
        speeds = [(k+1)**i for i in range(n)]

        def powers(a):
            return {sum(a[j] for j in word) for size in range(k+1)
                    for word in combinations_with_replacement(range(n), size)}

        assert len(powers(speeds)) == comb(k+n, n)
        if k >= 2:
            speeds[1] = 2*speeds[0]
            assert len(powers(speeds)) < comb(k+n, n)
        count += 1
    return count


def charts():
    # The homogeneous coordinate-plane model checks the exact factor
    # lambda^b after taking all initial power roots.
    count = 0
    for q, ell, lam in product(range(1, 5), range(1, 4), [2, 3, 5, 7]):
        for b in range(1, q+1):
            d = q - b + ell - 1
            samples = []
            for n in range(b*lam, b*lam+d+1):
                samples.append(sum(comb(n - sum(exp) + d, d)
                                   for exp in product(range(lam), repeat=b)))
            for _ in range(d):
                samples = [y-x for x, y in zip(samples, samples[1:])]
            assert samples == [lam**b]
            count += 1
    return count


if __name__ == "__main__":
    profiles, strict = flags()
    print("Checked", pcurvature(), "variable-coefficient p-powers,",
          profiles, "rank pairs including", strict,
          "proper components with dominant initial projection,",
          hilbert(), "Hilbert bounds,", orbit(), "power maps and",
          charts(), "chart degree factors.")
