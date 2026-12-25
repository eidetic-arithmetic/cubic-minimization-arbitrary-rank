"""Finite checks for preservation of all output bits in weighted.tex."""
from itertools import product
from math import prod
from random import Random

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29)


def check_system(rows, rhs, p):
    n = len(rows[0])
    m = len(rows)
    base = 2
    while base <= 4 * max(sum(map(abs, row)) + abs(r)
                          for row, r in zip(rows, rhs, strict=True)):
        base *= 2
    scale = base**m
    D = scale << (p + 2)
    e = D.bit_length() - 1 + n + 4
    factors = [prime ** e for prime in PRIMES[:n]]
    K = prod(factors)
    c = [sum(row[i] * base**k for k, row in enumerate(rows)) +
         (scale << i if i < p else 0) for i in range(n)]
    constant = sum((2 * r - sum(row)) * base**k
                   for k, (row, r) in enumerate(zip(rows, rhs, strict=True)))
    w = []
    for a, f, prime in zip(c, factors, PRIMES[:n], strict=True):
        t = a * pow(K//f, -1, D) % D
        if t % prime == 0:
            t += D
        w.append(t * (K//f))
    H = sum(w)
    assert 2 * H < K
    naive, recovered = set(), set()
    seen = set()
    # Enumerate the square roots by independent CRT recombination.
    for bits in product((0, 1), repeat=n):
        if all(sum(b*d for b, d in zip(bits, row, strict=True)) == r
               for row, r in zip(rows, rhs, strict=True)):
            naive.add(sum(b << i for i, b in enumerate(bits[:p])))
        x = sum((2*b-1)*H*(K//f)*pow(K//f, -1, f)
                for b, f in zip(bits, factors, strict=True)) % K
        if 2*x > K:
            x -= K
        assert x not in seen
        seen.add(x)
        assert abs(x) <= H and (x*x - H*H) % K == 0
        assert x == sum((2*b-1)*v for b, v in zip(bits, w, strict=True))
        residue = (x - constant + scale * ((1 << p) - 1)) % D
        if residue % (2 * scale) == 0 and residue // (2 * scale) < 1 << p:
            recovered.add(residue // (2 * scale))
    assert naive == recovered
    return len(seen), len(naive)


def check_price():
    # Perturb the rounded output coordinates independently.
    from check_gates import unit_step, dot
    rng = Random(74113)
    for j in range(1, 8):
        M = 2**(2**j)
        K = 8*(4*(5+2*j))**2
        for _ in range(400):
            t = 2 * rng.randrange(1, 5*M)
            P = 0
            v = [t//2]*4
            for i in range(j):
                ideal = unit_step(v)
                w = [min(t, max(-t, (a+t//2)//t+rng.randint(-1, 1)))
                     for a in ideal]
                P = P*K + t*dot(w, w)-2*dot(w, ideal)+2*t*dot(v, v)-t**3
                v = w
            assert 16*P*M*M >= 8*t*(M*v[0]-t)**2


def check_payload():
    rng = Random(74114)
    count = valid = empty = 0
    for _ in range(350):
        n = rng.randint(1, 9)
        p = rng.randint(1, n)
        rows = [[rng.randint(-2, 2) for _ in range(n)]
                for _ in range(rng.randint(1, 6))]
        bits = [rng.randint(0, 1) for _ in range(n)]
        rhs = [sum(b*d for b, d in zip(bits, row, strict=True)) for row in rows]
        if rng.randrange(2):
            rhs[0] += 1
        nroots, found = check_system(rows, rhs, p)
        count += nroots
        valid += found
        empty += int(found == 0)
    print("CRT roots:", count, "payloads:", valid, "empty systems:", empty)


if __name__ == "__main__":
    check_price()
    check_payload()
