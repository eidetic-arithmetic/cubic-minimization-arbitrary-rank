"""Finite checks for one-row.md and the constructive part of pivots.md."""

from itertools import product
from math import comb, gcd, prod
from random import Random

from sympy import Matrix, Poly, Symbol, cyclotomic_poly, primerange


def quotient():
    # Exercise (6) on small independent powers, using the proof's numerical
    # inequalities directly so we can enumerate the whole interval of w.
    total = hits = 0
    for radix, exponent, degree, divisor in [(2, 17, 6, 55), (4, 9, 3, 59)]:
        top, scale = radix**exponent, radix**degree
        assert divisor < scale and top % scale == 0
        for x, y in product(range((divisor + 15) // 16), range(top // (16 * scale))):
            assert 16*x < divisor and scale*y < top // 16
            for w in range(top // (8 * scale)):
                left = divisor*w + y
                congruent = (scale*left - 2*x) % (top-2) == 0
                assert congruent == (left == (top // scale)*x)
                hits += congruent
                total += 1
    assert 0 < hits < total
    print(total, "quotient tests,", hits, "exact equalities")


def addresses():
    rng = Random(23081)
    total = 0
    for n in (48, 53, 80, 111):
        primes = list(primerange(2, 10000))[:n+1]
        indices = [1] + primes
        k = 2**n
        length = 1 << (8*(n + 10)**3 - 1).bit_length()
        degree = length * sum(indices)
        assert 8*degree < k and k % length == 0
        assert all(length*(1 + sum(max(p, q) for q in indices if p != q)) < k
                   for p in indices)
        power = k - degree
        shifts = {p: length*(power // (length*p)) for p in indices}
        assert shifts[1] == power
        modulus = prod(primes)
        assert modulus > power
        counts = dict.fromkeys(indices, 0)
        for e in [0, 1, power - 1] + [rng.randrange(power) for _ in range(n-3)]:
            h = e*modulus // power
            c = {p: h*pow(modulus // p, -1, p) % p for p in primes}
            c0, rem = divmod(h - sum(c[p]*(modulus // p) for p in primes), modulus)
            assert rem == 0 and -(n+1) <= c0 <= 0
            prime_steps = sum(c[p]*shifts[p] for p in primes)
            d = e - c0*power - prime_steps
            assert 0 <= d < 1 + degree
            assert d + prime_steps + power == e + (1-c0)*power < (n+4)*k
            counts[1] += 2-c0
            for p in primes:
                counts[p] += c[p]
            total += 1
        assert all((n+10)*counts[p] <= length*p // 4 for p in indices)
    print(total, "addresses including endpoints and zero")


def packing():
    # Use small lists meeting (7) directly, with b=2 and digit inputs
    # and outputs < U. The reduction's larger b handles longer inputs.
    k, length, indices = 512, 8, (1, 2, 3)
    radix = 2**k
    top = radix**k
    degree = length*sum(indices)
    scale = radix**degree
    power = k-degree
    assert 8*degree < k
    factors = {p: radix**(length*p) - 2**length for p in indices}
    divisor = prod(factors.values())
    x = y = 0
    increments = []
    for p in indices:
        shift = length*(power // (length*p))
        rem = power - p*shift
        factor = factors[p]
        cofactor = divisor // factor
        loss = gcd(factor, cofactor*radix**rem)
        assert 1 < loss < radix
        inputs = [2**(p+j) + j for j in range(p)]
        outputs = [a << shift for a in inputs]
        assert max(inputs+outputs) < radix
        assert 2*len(inputs) <= length*p // 4
        x += cofactor*sum(radix**(2*j)*v for j, v in enumerate(inputs))
        y += cofactor*sum(radix**(rem+2*j)*v for j, v in enumerate(outputs))
        increments.extend(cofactor*radix**(rem+2*j) for j in range(p))
    assert 16*x < divisor and y < scale**2
    w, rem = divmod(radix**power*x - y, divisor)
    assert rem == 0 and 0 <= 8*scale*w < top
    assert (scale*(divisor*w+y) - 2*x) % (top-2) == 0
    rejected = 0
    for errors in product((-1, 0, 1), repeat=len(increments)):
        if any(errors):
            delta = sum(c*v for c, v in zip(errors, increments))
            assert 0 <= y+delta < scale**2 and delta % divisor
            rejected += 1
    print(len(increments), "packed products,", rejected, "corruptions excluded")


def pivots():
    # Construct the simultaneous Bezout identity in §2. Include the zero
    # root, both signs of j, repeated factors and nontrivial content.
    z = Symbol("z")
    specs = [(None, 0, 2), (1, 1, 3), (1, 4, 2), (-1, 1, 2), (-2, 3, 1)]
    factors = []
    for j, order, mult in specs:
        if j is None:
            factor = Poly(z, z)
        else:
            factor = Poly(cyclotomic_poly(order, z * 2**max(0, -j) / 2**max(0, j)), z)
            factor = factor.clear_denoms(convert=True)[1].primitive()[1]
        factors.append(factor**mult)
    full = prod(factors)
    cofactors = [full.exquo(f) for f in factors]
    terms = [(i, l) for i, f in enumerate(factors) for l in range(f.degree())]
    matrix = Matrix([[cofactors[i].nth(row-l) if row >= l else 0 for i, l in terms]
                     for row in range(full.degree())])
    common = abs(int(matrix.det()))
    coeffs = matrix.inv()[:, 0]*common
    assert common and all(v.is_Integer for v in coeffs)
    content, c0 = 15, 2**20
    corrections = 0
    for k in list(range(18, 43)) + [64, 127, 256]:
        u = 2**k
        target = u**k
        parts = []
        for (j, order, mult), f in zip(specs, factors):
            if j is None:
                value = 0
            else:
                h, t = divmod(k, order)
                if j >= 0:
                    value = u**(t+j)*sum(comb(h, i)*(c0 // 2**(j*(t+order*i))) *
                                         (u**order - 2**(j*order))**i for i in range(mult))
                else:
                    w = 2**(-j)*u
                    inverse = -(int(f.eval(u)) - int(f.eval(0))) // (u*int(f.eval(0)))
                    value = c0*inverse**(-j)*w**t*sum(comb(h, i)*(w**order-1)**i
                                                      for i in range(mult))
            assert (c0*target - value) % int(f.eval(u)) == 0
            parts.append(value)
        weights = [int(v)*u**l*int(cofactors[i].eval(u)) for (i, l), v in zip(terms, coeffs)]
        assert sum(weights) == common
        c = common*c0*content
        value = content*sum(w*parts[i] for (i, _), w in zip(terms, weights))
        divisor = content*int(full.eval(u))
        t, rem = divmod(c*target-value, divisor)
        assert rem == 0
        corrected = value + (t % c)*divisor
        for b, error in product((-3, 0, 1, 17), (-1, 0, 1)):
            a = -target*b + error
            assert ((c*a + corrected*b) % (c*divisor) == 0) == (error == 0)
            corrections += 1
    print(corrections, "cleared congruences on a mixed repeated pivot")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    quotient()
    addresses()
    packing()
    pivots()
