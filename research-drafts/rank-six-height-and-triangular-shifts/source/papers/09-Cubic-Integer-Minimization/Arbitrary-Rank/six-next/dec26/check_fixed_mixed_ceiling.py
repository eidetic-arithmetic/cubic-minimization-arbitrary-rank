"""Numerical size checks on the degree-19 zero product certificates.

Run leancap-run python3 -B check_fixed_mixed_ceiling.py [k ...].
The nonzero cases use check_fixed_mixed_levels.py.
"""
from check_fixed_product import np, fmpz_mat, nmod_mat, S, mod, factor, solve
from check_fixed_levels import short_rows
from collections import defaultdict
import check_fixed_jets as J
from check_fixed_product import split_integer


def rule(k):
    """Replace the square of the last scaled error."""
    out = {}
    for t, v in J.equation(S.Rational(k, 36)).items():
        a, b, c, d = t
        coef = v * 36 ** a * 6 ** (b + c) * 3 ** d / 9
        assert coef.denominator == 1
        out[t] = int(coef)
    return out


def zmat(k):
    """Multiply the degree-19 jet by the common unit A^19 to avoid negative powers."""
    cs = sorted(J.sections(19), key=lambda t: (sum(t), t))
    rs = sorted(J.terms(39), key=lambda t: (J.weight(t) > 38, -t[0]))
    ix = {t: i for i, t in enumerate(rs)}
    N = len(ix)
    lens = np.asarray([sum((t[0] >= 19 - i and J.weight(t) <= 38 for t in rs)) for i in range(20)])
    F = rule(k)
    val = np.zeros((14, N), dtype=object)
    for a, b, d, l in sorted(rs, key=J.weight):
        j = ix[a, b, d, l]
        if a + b + d == 0:
            val[l, j] = 1
        for i in range(J.weight((a, b, d, l)) // 3, 1, -1):
            val[i, j] = sum((co * val[i - 2 + L, ix[a - A, b - B, d - D, l]] for (A, B, D, L), co in F.items() if a >= A and b >= B and (d >= D) and (i - 2 + L < 14)))

    def shift(axis):
        tmp = []
        for i, t in enumerate(rs):
            u = list(t)
            u[axis] += 1
            if tuple(u) in ix:
                tmp.append((ix[tuple(u)], i))
        return tuple((np.asarray(v) for v in zip(*tmp)))
    (s, r), (a, b), (c, d) = [shift(i) for i in range(3)]

    def times(X, k, i=None, j=None):
        A = X.copy()
        A[s] += k * X[r]
        if i is not None:
            A[i] += 6 * X[j]
        return A

    def Ax(X):
        return times(X, -12, a, b)

    def By(X):
        return times(X, 12, c, d)
    T = np.zeros((len(cs), N), dtype=object)
    loc = defaultdict(lambda: defaultdict(list))
    for i, (x, z, y, v, w, t) in enumerate(cs):
        loc[v, z][x + w, y + w].append(i)

    def build(x, y, ar, L):
        if (x, y) in L:
            pos = L[x, y]
            T[pos[-1]] = ar
            for pre, nxt in zip(pos[-2::-1], pos[:0:-1]):
                T[pre, s] = T[nxt, r]
        if any((i == x and j > y for i, j in L)):
            build(x, y + 1, By(ar), L)
        if y == 0 and any((i > x for i, j in L)):
            build(x + 1, 0, Ax(ar), L)
    H0 = val[0]
    H1 = times(H0, 6) + 3 * val[1]
    H2 = times(H1 + 3 * val[1], 6) + 9 * val[2]
    for v, H in enumerate([H0, H1, H2]):
        base = [H]
        for i in range(19):
            base.append(Ax(base[-1]))
        for z in range(20):
            if (v, z) not in loc:
                continue
            G = base[19 - z]
            for j in range(z):
                G = times(G, -18)
            build(0, 0, G, loc[v, z])
    return (F, cs, rs, lens, T)


def zero(k):
    """Check all 1274 columns over the integers before keeping the weight-39 terms."""
    F, cs, rs, lens, T = zmat(k)
    m = lens[-1]
    A = fmpz_mat(lift(split_integer(T[:, :m], 65519), cs, lens, 65519))
    assert A.nrows() == 7 and max((abs(int(x)).bit_length() for row in A.tolist() for x in row)) <= 300
    for i in range(0, m, 100):
        chunk = fmpz_mat(T[:, i:min(m, i + 100)].tolist())
        assert (A * chunk).is_zero()
    lead = A * fmpz_mat(T[:, m:].tolist())
    return (F, rs[m:], lead.tolist())


def lift(digits, cs, lens, p, max_steps=360):
    """Find candidates. Only the separate exact checks certify these rows."""
    n = len(cs)
    m = lens[-1]
    M = digits[0].T.toarray(order='C')
    mod(M, p)
    log, lo, fp = factor(M, cs, lens, p)
    assert len(fp) == 7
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
        if step == 20 or step % 90 == 0:
            out = short_rows(coeffs, p, len(digits), n)
            if out is not None:
                return out
        X = solve(parts[0].T, log, lo, fp, n, p)
    raise ValueError('More lifting precision required')


def zcheck(k):
    """Check the support, coefficient heights and product rank for the numerical cutoff."""
    F, rs, lead = zero(k)
    assert max((abs(int(x)).bit_length() for row in lead for x in row)) <= 300
    assert all((not int(x) or J.allowed(t) for row in lead for t, x in zip(rs, row)))
    terms = J.graded(24)
    goal = [t for t in J.graded(63) if J.allowed(t)]
    idx = {t: j for j, t in enumerate(goal)}
    assert len(goal) == 233 and len(terms) == 45
    initial = [(t, x) for t, x in F.items() if J.weight(t) == 6]
    out = []
    for row in lead:
        for t in terms:
            V = [0] * len(goal)
            for u, x in zip(rs, row):
                if not x:
                    continue
                a, b, c, d = map(sum, zip(t, u))
                if d <= 1:
                    V[idx[a, b, c, d]] += int(x)
                else:
                    for (r, i, j, l), v in initial:
                        V[idx[a + r, b + i, c + j, l]] += v * int(x)
            out.append(V)
    assert max((abs(x).bit_length() for row in out for x in row)) <= 320
    assert nmod_mat(out, 100003).rank() == 233
    print('36f =', k, 'rank 233 and both coefficient caps checked', flush=True)


if __name__ == '__main__':
    import sys
    assert S.isprime(100003)
    for k in list(map(int, sys.argv[1:])) or range(-36, 10):
        zcheck(k)
