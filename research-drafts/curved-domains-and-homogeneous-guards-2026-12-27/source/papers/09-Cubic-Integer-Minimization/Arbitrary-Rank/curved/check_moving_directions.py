"""Integer checks for moving-directions.md. No external dependencies."""

from itertools import product
from math import isqrt, gcd


def ternary(n):
    if n < 0:
        return False
    if n == 0:
        return True
    while n % 4 == 0:
        n //= 4
    return n % 8 != 7


def valuation(n):
    assert n
    return (n & -n).bit_length() - 1


def test_scales():
    # At a true scale r the residual is r^2(1+8h). Test h exhaustively
    # on this window by adding the permitted progressions to the squares.
    limit = 40000
    squares = {i*i for i in range(isqrt(limit)+1)}
    pairs = {x+y for x in squares for y in squares if x+y <= limit}
    sums = {x+y for x in pairs for y in squares if x+y <= limit}
    assert all((n in sums) == ternary(n) for n in range(limit+1))

    def image(r):
        step = 8*r*r
        out = set()
        for a in sums:
            start = a+r*r
            if start <= limit and start not in out:
                out.update(range(start, limit+1, step))
        return out

    first, extra, second = map(image, (1, 40, 64))
    assert first & second and (first & second) <= extra
    assert 1 in first and 1 not in extra
    assert 4096 in second and 4096 not in (first | extra)
    # The valuation argument at both signs of R also allows testing sizes
    # far beyond the direct ternary-sum window.
    count = 0
    for j in range(21):
        a = 64**j
        for r in range(1, min(80, a)+1):
            for h in range(9):
                if r > a or valuation(r) >= 6*j-1:
                    continue
                assert not ternary(a*a-r*r*(1+8*h))
                count += 1
        if j:
            assert a//2 not in {u*64**i for u in (1, 40) for i in range(j+1)}
            assert (a//2)**2*9 > a*a
        assert a % 3 == 1 and (40*a) % 3 == 1
    return len(first & second), count


def residuals():
    total = 0
    for a, b in product(range(-9, 10), repeat=2):
        x = (a, b, a*b)
        s = 1+sum(t*t for t in x)
        for e in product(range(-2, 3), repeat=3):
            u, v, w = [s*t+j for t, j in zip(x, e)]
            assert u*v-s*w == s*(a*e[1]+b*e[0]-e[2])+e[0]*e[1]
            assert s != 0
            if not any(e):
                assert u*v-s*w == 0
            total += 1
    return total


def rank_mod(matrix, p):
    b = [[x % p for x in row] for row in matrix]
    r = 0
    for c in range(len(b[0])):
        j = next((j for j in range(r, len(b)) if b[j][c]), None)
        if j is None:
            continue
        b[j], b[r] = b[r], b[j]
        v = pow(b[r][c], -1, p)
        for i in range(r+1, len(b)):
            t = b[i][c]*v % p
            b[i] = [(x-t*y) % p for x, y in zip(b[i], b[r])]
        r += 1
    return r


def rank_test():
    # Model the two blocks of dimension five in (3), including points on
    # the exceptional quadric v^t v+3=0. Here C projects to the last five.
    tested = singular = 0
    for p, abc in product((3, 5, 7, 11, 13), product(range(-3, 4), repeat=3)):
        v = tuple(abc[i % 3] + i % 2 for i in range(10))
        s = 3+sum(x*x for x in v)
        m = [[(s+(i >= 5))*(i == j)-x*y for j, y in enumerate(v)]
             for i, x in enumerate(v)]
        assert rank_mod(m, p)+1 >= 5
        singular += s % p == 0
        tested += 1
    assert singular
    return tested, singular


def scaling():
    count = 0
    for D, p in product(range(1, 21), (2, 3, 5)):
        if 2*D % p:
            continue
        l = 4*D
        while l % p == 0:
            l //= p
        assert gcd(l, p) == 1
        h = 1
        while (p**h-1) % l:
            h += 1
        for denom in range(1, 2*D+1):
            if (2*D) % denom or denom % p == 0:
                continue
            assert (p**h-1) % denom == 0
            count += 1
    return count


if __name__ == "__main__":
    print("Scale overlaps and dyadic exclusions", test_scales())
    print("Quadratic residuals", residuals())
    print("Block ranks and exceptional specializations", rank_test())
    print("Coset-preserving scales", scaling())
