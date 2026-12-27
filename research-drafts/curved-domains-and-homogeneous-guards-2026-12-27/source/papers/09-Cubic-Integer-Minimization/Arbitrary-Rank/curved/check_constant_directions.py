"""Exact finite checks for constant-directions.md. Standard library only."""

from itertools import combinations, product
from math import isqrt, prod

from check_scalar_image import M as minimum_scale, lift, value


def three(n):
    if not n:
        return True
    while n % 4 == 0:
        n //= 4
    return n % 8 != 7


def exponent(n):
    return (n & -n).bit_length() - 1


def decode_three(q, M, A):
    """Reduce to at most one bit, assuming an infinite A."""
    if q % (M*M):
        return any(2**(2**(j+2)) == q and A(j)
                   for j in range(M.bit_length())
                   if 2**(j+2) < (M*M).bit_length())
    e = exponent(q)
    if e % 2 or (-q // (2**e)) % 8 != 7:
        return True
    for j in range((e+3).bit_length()):
        E = 2**(j+2)
        if e <= E < e+3:
            n = 2**E
            return n >= q and three((n-q)//(M*M)) and A(j)
    return False


def ternary():
    sums = {a*a+b*b+c*c for a, b, c in product(range(25), repeat=3)}
    assert all((n in sums) == three(n) for n in range(25**2))
    entries = [2**(2**(j+2)) for j in range(13)]
    for small, large in combinations(entries, 2):
        assert not three(large-small)
    count = 0
    for phase in range(3):
        def A(j):
            return j % 3 == phase
        for M in (2, 4, 16, 128, 2**minimum_scale.bit_length()):
            selected = [n for j, n in enumerate(entries) if A(j)]
            # The last present level already tests the stable class.
            targets = list(range(1, 2001))
            for n in entries[:9]:
                targets += [n+t*M*M for t in range(-20, 21) if n+t*M*M > 0]
                targets += [n*i for i in range(1, 20)]
            for q in targets:
                actual = any(n >= q and (n-q) % (M*M) == 0
                             and three((n-q)//(M*M)) for n in selected)
                assert decode_three(q, M, A) == actual
                count += 1
    return count


def primes():
    n = 3
    while True:
        if all(n % i for i in range(3, isqrt(n)+1, 2)):
            yield n
        n += 4


def window(B):
    ps = primes()
    modulus, residue = 1, 0
    witnesses = {}
    for t in range(-B, B+1):
        p = next(ps)
        step = (p-t-residue)*pow(modulus, -1, p*p) % (p*p)
        residue += modulus*step
        modulus *= p*p
        witnesses[t] = p
    lower = 2*B+2
    n = lower + (residue-lower) % modulus
    assert n > 2*B+1 and n-modulus <= 2*B+1
    for t, p in witnesses.items():
        assert (n+t) % (p*p) == p
        assert p % 4 == 3
    return n


def binary():
    assert window(0) == 3
    second = window(3)
    count = 0
    for B in (0, 1, 3, 12, 19, 90):
        n = window(B)
        for a, b in product(range(-12, 13), repeat=2):
            assert abs(n-a*a-b*b) > B
            count += 1
    M = 2**minimum_scale.bit_length()
    for n in (3, second, 2**64, 2**128):
        v, w = lift(n)
        for s, a, b in product(range(-2, 3), repeat=3):
            _, G, _ = value(v, w, [0]*4, s)
            assert M*M*(G+a*a+b*b)-n == M*M*(s*s+a*a+b*b)-n
    return count, second.bit_length()


def avoiding():
    # Bad-prime pigeonhole in the infinite bounded-below part of (2).
    offsets = [6*j*j+1 for j in range(1, 5)]
    powers = []
    for p in (2, 3, 5):
        m = p
        while len({s % m for s in offsets}) < 4:
            m *= p
        powers.append(m)
    for n in range(prod(powers)):
        assert any(all((n-s) % m for m in powers) for s in offsets)
    return prod(powers)


if __name__ == "__main__":
    print("ternary decodings", ternary())
    print("binary tests, bits in second level", binary())
    print("bad-prime residue choices", avoiding())
