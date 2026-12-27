"""The nonzero products when XY=(n-1/2)W on the fixed integer triangle.

Run leancap-run python3 -B check_fixed_mixed_levels.py [k c].
See fixed-mixed-levels.md for the proof and the coordinates of the jet.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import comb
import sys
from check_fixed_product import np, factor, fmpz_mat, mod, nmod_mat, S, solve, split_integer
from check_fixed_levels import short_rows


def wt(t):
    return 2 * t[0] + 3 * sum(t[1:])


def local(k, c):
    """Start with x,y,p,q before the diagonal scaling. The two equations lead with p² and q²."""
    h, x, y, p, q = S.symbols('h x y p q')
    L, T = (1 - 3 * h, 1 + 3 * h)
    X, Y = (1 - 2 * h + x, 1 + 2 * h + y)
    Z, V = (1 - h + p + q, 1 + h + p - q)
    W = X * Y
    f = L ** 3 + T ** 3 + X ** 3 + Y ** 3 + W ** 3 + 2 * Z ** 3 + 2 * V ** 3 - 3 * (L * X * Z + Z * W * V + T * Y * V) - 27 * T * h ** 2 - 6 * k * h ** 3
    g = (X * Z - L) * (Y * V - T) - 36 * c * h ** 3
    return [S.Poly(u / 24, h, x, y, p, q) for u in [f + 15 * g, f - 9 * g]]


def cols(n):
    """Order (x,y,z,v,w,t) in the normalized original entries. Keep the trivial radical character."""
    for z in range(n + 1):
        for x in range(n - z + 1):
            for y in range(1 if x else n - z + 1):
                for v in range(min(2, n - x - y - z) + 1):
                    for w in range(1 if z >= 4 or z * v else n - x - y - z - v + 1):
                        if (x + 2 * z + w) % 3 or (y + 2 * v + w) % 3:
                            continue
                        for t in range(n - x - y - z - v - w + 1):
                            yield (x, y, z, v, w, t)


def rows(w):
    """Normal jet monomials in sigma,x,y,p,q."""
    for h in range(w // 2 + 1):
        for p in range(2):
            for q in range(2):
                for i in range((w - 2 * h) // 3 - p - q + 1):
                    for j in range((w - 2 * h) // 3 - p - q - i + 1):
                        yield (h, i, j, p, q)


def scaled(k, c):
    """Return the integral replacement rules for the two squares in the scaled coordinates."""
    out = []
    for axis, pol in enumerate(local(k, c)):
        r = {}
        for t, a in pol.terms():
            h, x, y, p, q = t
            assert wt(t) >= 6
            co = -a * 12 ** h * 24 ** (x + y) * 6 ** (p + q) / 36
            assert co.q == 1, (t, co)
            if t[3 + axis] == 2 and sum(t) == 2:
                assert co == -1
            else:
                assert wt(t) > 6 or p + q < 2
                r[t] = int(co)
        out.append(r)
    return out


def exact_powers(rs, k, c):
    """Reduce p^i q^j by increasing output weight and decreasing input degree at each target."""
    f, g = scaled(k, c)
    n = max((wt(t) for t in rs)) // 3
    idx = {t: i for i, t in enumerate(rs)}
    vals = [[[0] * len(rs) for j in range(n + 1 - i)] for i in range(n + 1)]
    for a, b, d, e, r in sorted(rs, key=wt):
        base = idx[a, b, d, e, r]
        if a + b + d == 0:
            vals[e][r][base] = 1
        for h in range(wt((a, b, d, e, r)) // 3, 1, -1):
            for i in range(h + 1):
                j = h - i
                if i <= 1 and j <= 1:
                    continue
                eq = f if i >= 2 else g
                x, y = (i - 2, j) if i >= 2 else (i, j - 2)
                v = 0
                for (aa, bb, dd, ee, rr), co in eq.items():
                    if a < aa or b < bb or d < dd or (x + y + ee + rr > n):
                        continue
                    v += co * vals[x + ee][y + rr][idx[a - aa, b - bb, d - dd, e, r]]
                vals[i][j][base] = v
    return [[np.asarray(v, dtype=object) for v in r] for r in vals]


def matrix(n, k, c):
    """Each row is one global section. Its last 196 columns have weight 43."""
    cs = sorted(cols(n), key=lambda t: (sum(t), t))
    rs = sorted(rows(2 * n + 1), key=lambda t: (wt(t) > 2 * n, -t[0]))
    powers = exact_powers(rs, k, c)
    idx = {t: i for i, t in enumerate(rs)}
    lens = np.asarray([sum((t[0] >= n - i and wt(t) <= 2 * n for t in rs)) for i in range(n + 1)])

    def shift(axis):
        tmp = []
        for i, t in enumerate(rs):
            u = list(t)
            u[axis] += 1
            if tuple(u) in idx:
                tmp.append((idx[tuple(u)], i))
        return tuple((np.asarray(v) for v in zip(*tmp)))
    N = len(rs)
    T = np.zeros((len(cs), N), dtype=object)
    (s, r), (u, v), (a, b) = [shift(i) for i in (0, 1, 2)]
    loc = defaultdict(lambda: defaultdict(list))
    for i, (x, y, z, d, w, t) in enumerate(cs):
        loc[z, d][x + w, y + w].append(i)

    def build(x, y, ar, L):
        if (x, y) in L:
            pos = L[x, y]
            T[pos[-1]] = ar
            for pre, nxt in zip(pos[-2::-1], pos[:0:-1]):
                T[pre, s] = T[nxt, r]
        if any((i == x and j > y for i, j in L)):
            A = ar.copy()
            A[s] += 24 * ar[r]
            A[a] += 24 * ar[b]
            build(x, y + 1, A, L)
        if y == 0 and any((i > x for i, j in L)):
            A = ar.copy()
            A[s] -= 24 * ar[r]
            A[u] += 24 * ar[v]
            build(x + 1, 0, A, L)
    seeds = []
    for j in range(3):
        level = []
        for i in range(n + 1):
            v0 = np.zeros(N, dtype=object)
            if i + j < len(powers):
                for a0 in range(i + 1):
                    for b0 in range(j + 1):
                        v0 += powers[i + j - a0 - b0][a0 + b0] * (comb(i, a0) * comb(j, b0) * (-1) ** b0 * 6 ** (i + j))
            level.append(v0)
        seeds.append(level)
    for d in range(3):
        data = seeds[0]
        for z in range(n + 1):
            if (z, d) in loc:
                build(0, 0, data[0], loc[z, d])
            data = plus(data, -12, s, r)
        seeds = [plus2(A, B, 12, s, r) for A, B in zip(seeds, seeds[1:])]
    return (T, cs, rs, lens)


def plus2(A, B, k, s, r):
    """Binomial shift for an array of powers. The next entry is a*(1+k*sigma)+b."""
    out = []
    for a, b in zip(A, B):
        u = a + b
        u[s] += k * a[r]
        out.append(u)
    return out


def plus(A, k, s, r):
    return plus2(A, A[1:], k, s, r)


def lift(digits, cs, lens, p, max_steps=360):
    """Find candidates. Only the separate exact checks certify these rows."""
    n = len(cs)
    m = lens[-1]
    M = digits[0].T.toarray(order='C')
    mod(M, p)
    log, lo, fp = factor(M, cs, lens, p)
    assert len(fp) == 11
    X = solve(-digits[0][:, fp].T.toarray(), log, lo, fp, n, p)
    X[:, fp] = np.eye(len(fp))
    del M
    parts = np.zeros((len(digits) + 1, m, len(fp)), dtype=np.float64)
    coeffs = []
    for step in range(1, max_steps + 1):
        X = np.ascontiguousarray(X)
        coeffs.append(X.astype(np.uint16))
        Y = np.ascontiguousarray(X.T)
        for i, A in enumerate(digits):
            parts[i] -= A @ Y
        assert np.max(abs(parts)) < 2 ** 52
        assert not np.count_nonzero(parts[0] % p)
        parts[1] += parts[0] / p
        parts[:-1] = parts[1:]
        parts[-1] = 0
        for i in range(len(digits)):
            carried = np.rint(parts[i] / p)
            parts[i] -= carried * p
            parts[i + 1] += carried
        if step == 45 or step % 90 == 0:
            out = short_rows(coeffs, p, len(digits), n)
            if out is not None:
                return out
        X = solve(parts[0].T, log, lo, fp, n, p)
    raise ValueError('More lifting precision required')


def terms(d):
    """Normal monomials in A,B,x,y after eliminating x²."""
    return [(a, b, x, d - a - b - x) for x in range(2) for a in range(d - x + 1) for b in range(d - x - a + 1)]


def check(lead, rs, k, c):
    """Reduce on the symmetric quadric, test both coefficient restrictions over Q, then use ranks mod p."""
    den = 1728 * c
    p = 65519
    q = {(0, 0, 0, 2): Fraction(-1), (0, 0, 1, 1): Fraction(-1, 2), (1, 0, 1, 0): Fraction(1, 4), (0, 1, 0, 1): Fraction(1, 4), (2, 0, 0, 0): Fraction(-1, 48), (0, 2, 0, 0): Fraction(-1, 48), (1, 1, 0, 0): Fraction(108 * c + 6 * k + 81, 108 * c * 96)}

    def add(a, b):
        return tuple((x + y for x, y in zip(a, b)))

    @cache
    def reduce(a, b, x, y):
        if x <= 1:
            return {(a, b, x, y): 1}
        out = defaultdict(int)
        for (r, s, t, u), co in q.items():
            for e, z in reduce(a + r, b + s, x + t - 2, y + u).items():
                out[e] += co * z
        return dict(out)
    P = {(1, 0, 0, 0): 1, (0, 1, 0, 0): 1, (0, 0, 1, 0): -4, (0, 0, 0, 1): -4}
    Q = {(1, 0, 0, 0): 1, (0, 1, 0, 0): -1, (0, 0, 1, 0): -4, (0, 0, 0, 1): 4}

    def mod(a):
        return a.numerator * pow(a.denominator, -1, p) % p
    forms = []
    for row in lead:
        out = defaultdict(int)
        for v, (h, x, y, i, j) in zip(row, rs):
            assert h % 3 == 2
            if not v:
                continue
            r = (h - 2) // 3
            W = {(r, r, x, y): int(v) * den ** (6 - r) * 2 ** (2 - i - j)}
            for F in [P] * i + [Q] * j:
                T = defaultdict(int)
                for e, z in W.items():
                    for g, w in F.items():
                        T[add(e, g)] += z * w
                W = T
            for (a, b, x, y), z in W.items():
                for e, w in reduce(a, b, x, y).items():
                    out[e] += z * w
        forms.append({e: z for e, z in out.items() if z})
    target = terms(18)

    def swap(T):
        out = defaultdict(int)
        for (a, b, x, y), z in T.items():
            for t, w in reduce(b, a, y, x).items():
                out[t] += z * w
        return out

    def forbidden(t):
        a, b, x, y = t
        return b == 0 and y <= 4 or (b == 1 and y == 0)

    def span_check(F):
        assert all((not z or not forbidden(e) for e, z in F.items()))
        assert all((not z or not forbidden(e) for e, z in swap(F).items()))
    matrix = []
    for F in forms:
        span_check(F)
        for t in terms(5):
            out = defaultdict(int)
            for e, z in F.items():
                for v, w in reduce(*add(t, e)).items():
                    out[v] += z * w
            matrix.append([mod(out[t]) for t in target])
    span_check({(9, 9, 0, 0): 1})
    B = [t for t in target if forbidden(t)]
    M = []
    for e in target:
        v = swap({e: 1})
        M.append([int(e == t) for t in B] + [mod(v[t]) for t in B])
    assert nmod_mat(M, p).rank() == 24 and nmod_mat(matrix, p).rank() == 337
    print('24 independent constraints and product rank 337 verified', flush=True)


def certify_initial_forms(k, c):
    h, x, y, p, q, A, B = S.symbols('h x y p q A B')
    F1, F2 = local(k, c)
    for poly, choice in [(F1, 15), (F2, -9)]:
        low = sum((a * h ** i * x ** j * y ** l * p ** m * q ** r for (i, j, l, m, r), a in poly.terms() if wt((i, j, l, m, r)) == 6))
        low = low.subs({x: 24 * x, y: 24 * y, h: 12 * h, p: 3 * (A + B - 4 * x - 4 * y), q: 3 * (A - B - 4 * x + 4 * y)}, simultaneous=True)
        E = 2 * A ** 2 - A * B + 2 * B ** 2 - 24 * A * x - 24 * B * y + 96 * x ** 2 + 48 * x * y + 96 * y ** 2
        F6 = 108 * E - (6 * k + 81) * (12 * h) ** 3
        G6 = 36 * (A * B - 1728 * c * h ** 3)
        assert S.expand(24 * low - F6 - choice * G6) == 0


def certificate(k, c):
    print('36f =', k, 'product =', c, flush=True)
    certify_initial_forms(k, c)
    n, p = (21, 65519)
    T, cs, rs, lens = matrix(n, k, c)
    m = lens[-1]
    assert S.isprime(p)
    assert T.shape == (2925, 3270) and m == 3074
    A = fmpz_mat(lift(split_integer(T[:, :m], p), cs, lens, p))
    assert A.nrows() == 11
    assert max(abs(int(v)) for row in A.tolist() for v in row) < 2**300
    for i in range(0, m, 100):
        chunk = fmpz_mat(T[:, i:min(m, i + 100)].tolist())
        assert (A * chunk).is_zero()
    lead = A * fmpz_mat(T[:, m:].tolist())
    assert max(abs(int(v)) for row in lead.tolist() for v in row) < 2**300
    check(lead.tolist(), rs[m:], k, c)


if __name__ == '__main__':
    levels = [(-1, 1), (1, 1), (5, 1), (7, 1), (5, -1), (7, -1)]
    for pair in [tuple(map(int, sys.argv[1:]))] if len(sys.argv) > 1 else levels:
        assert pair in levels
        certificate(*pair)
