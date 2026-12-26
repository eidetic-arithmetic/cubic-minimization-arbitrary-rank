"""Replay fixed-height.md. Run with python-flint and gmpy2, assertions on."""
from itertools import product

from flint import fmpz_mat
from gmpy2 import iroot, mpz

from check_big_visit import value

SHIFTS = (0, 5, 4, 1, 2, 3)
START = 1 << 18
SCHEDULE = (22, 30, 36, 47, 73, 140, 300, 625, 1320, 2800, 5800,
            12000, 25000, 53000, 110000, 230000, 480000, 1000000,
            2100000, 4100000)


def scaled_ray(bits):
    scale = mpz(1) << bits
    roots = [scale]
    for a in (2, 4, 3, 9, 6):
        target = mpz(a) << (3 * bits)
        r = iroot(target, 3)[0]
        assert r**3 <= target < (r + 1)**3
        roots.append(r)
    return roots


def small_points():
    scale, *roots = map(int, scaled_ray(48))

    def near(i, t, radius):
        center = roots[i] * t // scale
        return range(max(0, center - radius), center + radius + 1)

    for n in range(256):
        for x, z in product(near(0, n - 1, 8), near(1, n - 1, 8)):
            left = 36*(n - 1)**3 + 18*(x**3 + z**3) - 54*(n - 1)*x*z
            if left > 9 + 27*n:
                continue
            for y, v in product(near(2, n, 8), near(3, n, 8)):
                right = 36*n**3 + 12*y**3 + 8*v**3 - 36*n*y*v
                if left + right > 9 + 27*n:
                    continue
                for w in near(4, n, 20):
                    score = value(1, n, x, z, y, v, w)
                    if score <= 9:
                        yield (n, x, z, y, v, w, score)

    for n in range(256, START):
        labels = []
        for a, c in zip(roots, SHIFTS[1:]):
            t = a * (6*n - c)
            x = (t + 3*scale) // (6*scale)
            if n * (6*scale*x - t)**2 > (24*scale)**2:
                break
            labels.append(x)
        else:
            score = value(1, n, *labels)
            if score <= 9:
                yield (n, *labels, score)


# These functions just suggest rows. No bound relies on LLL quality,
# the accuracy of the truncated matrices, or properties of a returned basis.
def trim(matrix, keep):
    shift = max(abs(t).bit_length() for row in matrix for t in row) - keep
    if shift <= 0:
        return matrix
    return [[t >> shift for t in row] for row in matrix]


def multiply_first(matrix, bits):
    return [[row[0] << bits] + row[1:] for row in matrix]


def suggest(matrix, bits):
    """Scale the first column in two stages, passing back the row operations."""
    if bits <= 54:
        small = trim(multiply_first(matrix, bits), 110)
        return fmpz_mat(small).lll(transform=True)[1]
    first = bits // 2
    a = suggest(trim(matrix, first + 145), first)
    lifted = [list(map(int, row)) for row in (a * fmpz_mat(matrix)).tolist()]
    rest = bits - first
    b = suggest(trim(multiply_first(lifted, first), rest + 145), rest)
    return b * a


def interval(row, p):
    """Return the inclusive integer interval, or None if the row is useless."""
    scale = p[0]
    assert len(row) == len(p) == len(SHIFTS)
    size = sum(map(abs, row[1:]))
    slope = abs(sum(r*t for r, t in zip(row, p))) + size
    phase = sum(r*t*c for r, t, c in zip(row, p, SHIFTS)) % (6*scale)
    distance = min(phase, 6*scale - phase) - 5*size
    if distance > 0 and slope > 0:
        lo = (36*scale*size // distance + 1)**2
        hi = (distance - 1) // (12*slope)
        if lo <= hi:
            return lo, hi
    return None


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    points = list(small_points())
    at_zero = [t[-1] for t in points if t[0] == 0]
    assert (len(at_zero), min(at_zero), max(at_zero)) == (25, -36, 8)
    assert [t for t in points if t[0]] == [
        (1, 0, 0, 0, 0, 0, 9),
        (1, 0, 0, 1, 1, 0, -7),
        (1, 0, 0, 1, 1, 1, -1),
    ]
    print(len(points), "points below height", START)
    next_height = START
    for bits in SCHEDULE:
        p = scaled_ray(bits + 160)
        basis = [[int(t)] + [int(p[0]) if i == j else 0 for j in range(1, 6)]
                 for i, t in enumerate(p)]
        ends = []
        for candidate in suggest(basis, bits).tolist():
            row = [mpz(int(t)) for t in candidate]
            bounds = interval(row, p)
            if bounds and bounds[0] <= next_height <= bounds[1]:
                ends.append(bounds[1])
        assert ends, ("gap at precision", bits)
        end = max(ends)
        print(bits, "covers through a height with bit length", end.bit_length(),
              flush=True)
        next_height = end + 1
    assert next_height > mpz(10)**1000000
    print(len(SCHEDULE), "rows, continuous coverage through 10^1000000")


if __name__ == "__main__":
    check()
