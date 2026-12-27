"""Exact two-digit Witt tests and integer counts for witt-width.md."""

from itertools import permutations
from math import comb
from random import Random


def add(fun, key, val, p):
    val = (fun.get(key, 0) + val) % p
    if val:
        fun[key] = val
    else:
        fun.pop(key, None)


def mul(f, g, p):
    result = {}
    for (a, b), c in f.items():
        for (i, j), d in g.items():
            add(result, (a + i, b + j), c * d, p)
    return result


def witt_deriv(f, p):
    result = {}
    # Coefficient of t in F((x,y) +_W (t,0)).
    for (a, b), c in f.items():
        if a:
            add(result, (a - 1, b), a * c, p)
        if b:
            add(result, (a + p - 1, b - 1), -b * c, p)
    return result


def bounds(f, p):
    supp = [a + p*b for a, b in f]
    return min(supp), max(supp)


def determinant(f, p):
    d = max(b for a, b in f)
    rows = []
    for _ in range(d + 1):
        rows.append([{(a, 0): v for (a, b), v in f.items() if b == j}
                     for j in range(d + 1)])
        f = witt_deriv(f, p)
    det = {}
    for perm in permutations(range(d + 1)):
        sign = (-1)**sum(x > y for j, x in enumerate(perm) for y in perm[j+1:])
        term = {(0, 0): sign}
        for i, j in enumerate(perm):
            term = mul(term, rows[i][j], p)
        for power, c in term.items():
            add(det, power, c, p)
    return det


def test_descent():
    rng = Random(27)
    trials = 0
    for n, p in [(1, 17), (2, 83), (3, 257), (4, 631)]:
        assert p > (n+1)**4
        for _ in range(20):
            low = rng.randrange(8, 40)*p
            width = rng.randrange(1, p+1)
            f = {}
            for i in range(8):
                b = rng.randrange(n+1)
                a = low + rng.randrange(width+1) - p*b
                add(f, (a, b), rng.randrange(1, p), p)
            assert f
            dp = f
            for __ in range(p):
                dp = witt_deriv(dp, p)
            assert dp == {(a, b-1): (b*v) % p for (a, b), v in f.items() if b}
            d = max(b for a, b in f)
            g = determinant(f, p)
            assert g and all(b == 0 for a, b in g)
            lo, hi = bounds(f, p)
            wlo, whi = bounds(g, p)
            assert whi - wlo <= (d+1)*(hi-lo)
            h = g
            for __ in range(p):
                newer = witt_deriv(h, p)
                if not newer:
                    break
                h = newer
            assert h and all(a % p == 0 for a, b in h)
            trials += 1
    return trials


def power(f, k, p):
    result = {(0, 0): 1}
    for _ in range(k):
        result = mul(result, f, p)
    return result


def maximal_order(n, p, start, width, unit):
    # Columns are the allowed monomials. Read rows in increasing weight.
    x = {(0, 0): unit, (1, 0): 1}
    y = {(0, 1): 1}
    for i in range(1, p):
        add(y, (i, 0), -(comb(p, i)//p) * pow(unit, p-i, p), p)
    xp = [{(0, 0): 1}]
    for _ in range(start + width):
        xp.append(mul(xp[-1], x, p))
    cols = [mul(xp[r - p*b], power(y, b, p), p)
            for r in range(start, start+width+1)
            for b in range(n+1) if p*b <= r]
    rows = {}
    for a, b in sorted(set().union(*cols), key=lambda k: k[0]+p*k[1]):
        row = [col.get((a, b), 0) for col in cols]
        for i, val in enumerate(row):
            if val:
                if i not in rows:
                    rows[i] = [(t * pow(val, -1, p)) % p for t in row]
                    break
                row[:] = [(t-val*u) % p for t, u in zip(row, rows[i])]
        if len(rows) == len(cols):
            return a + p*b
    raise AssertionError("translation was not invertible")


def test_jets():
    trials = 0
    for n, p in [(1, 17), (2, 83)]:
        for interval in [(n*p, 0), (n*p, 3), ((n+1)*p+2, 2)]:
            for unit in [1, 2]:
                r = maximal_order(n, p, *interval, unit)
                width = interval[1]
                assert r <= 2*p + (n+1)*width
                assert max(0, r-2*p)**2 <= 48*width*p*n
                trials += 1
    return trials


def test_orbit():
    # Powers of (z_0,z_1), with the Teichmuller multiplier extracted.
    p = 83
    x = {(1, 0): 1}
    y = {(0, 1): 1}
    a, b = {(0, 0): 1}, {}
    for e in range(1, 101):
        v = mul(power(a, p, p), y, p)
        w = mul(power(x, p, p), b, p)
        for mon, coeff in w.items():
            add(v, mon, coeff, p)
        a, b = mul(a, x, p), v
        assert a == {(e, 0): 1}
        assert b == ({((e-1)*p, 1): e % p} if e % p else {})
    seen = 0
    for speeds in [(0, 1, 4), (2, 4, 9), (1, 8, 17), (0, 3, 6)]:
        i, j, k = speeds
        for u in range(1, p):
            xs = [pow(u, a, p) for a in speeds]
            assert (pow(xs[0], k-j, p)*pow(xs[2], j-i, p)
                    - pow(xs[1], k-i, p)) % p == 0
            if xs[0] != xs[1]:
                seen += 1
    assert seen > 250
    return seen


def test_volumes():
    # Number of weighted low-order jets in the vertical variables.
    count = 0
    for p in [2, 3, 5]:
        for m in range(1, 5):
            for b_num in [1, 2, 3, 5]:
                den = 3
                delta = (m*b_num*p**m)//den
                ways = [1]+[0]*delta
                for i in range(1, m+1):
                    u = p**i
                    for j in range(u, delta+1):
                        ways[j] += ways[j-u]
                assert sum(ways)*den**m >= b_num**m*p**(m*(m-1)//2)
                count += 1
    return count


if __name__ == "__main__":
    print("Checked", test_descent(), "determinants,", test_jets(),
          "translation ranks,", test_orbit(), "separated speeds and",
          test_volumes(), "weighted jet counts.")
