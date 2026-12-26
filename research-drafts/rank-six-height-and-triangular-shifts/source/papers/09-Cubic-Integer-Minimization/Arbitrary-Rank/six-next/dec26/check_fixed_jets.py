"""Degree 19 certificate for the zero branch on the fixed grid.

Run with leancap-run python3 -B check_fixed_jets.py for the full sublevel.
Supply a single integer (36 times the level) for just that certificate.
Requires python-flint and SymPy. All membership tests are over Q.
"""
from collections import defaultdict
from functools import cache
from math import comb
import sys

from flint import fmpq, fmpz, fmpz_mat, nmod_mat
import sympy as S


def sections(n):
    """Monomials x^a z^b y^c v^d w^e t^f in the trivial character."""
    for a in range(n + 1):
        for b in range(1 if a else n + 1):
            for c in range(1 if a else n - a - b + 1):
                for d in range(min(n - a - b - c, 2) + 1):
                    for e in range(1 if b else n - a - b - c - d + 1):
                        if (a + 2*b + e) % 3 or (c + 2*d + e) % 3:
                            continue
                        for f in range(n - a - b - c - d - e + 1):
                            yield a, b, c, d, e, f


def weight(t):
    return 2*t[0] + 3*sum(t[1:])


def terms(w):
    """Monomials of weight <= w after eliminating V^2."""
    for i in range(w//2 + 1):
        for j in range((w-2*i)//3 + 1):
            for k in range((w-2*i-3*j)//3 + 1):
                for l in range(min(1, (w-2*i-3*j-3*k)//3) + 1):
                    yield i, j, k, l


def graded(w):
    return [t for t in terms(w) if weight(t) == w]


def rational(a):
    return fmpq(int(a.p), int(a.q))


def equation(level):
    s, x, y, v = S.symbols("s x y v")
    X, Y, V = 1-s/3+x, 1+s/3+y, 1+s/6+v
    L, T = 1-s/2, 1+s/2
    Z, W = L/X, X*Y

    def norm(a, b, c):
        return a**3+b**3+c**3-3*a*b*c

    c = level+S.Rational(3, 8)
    g = norm(L, X, Z)+norm(Z, W, V)+norm(V, Y, T)-3*T*s**2/4-level*s**3
    F = (-1+3*s-c*s**3+X**3+(1+X**3)*Y**3+2*V**3-6*Y*V)*X**3+2*L**3
    assert S.cancel(g*X**3-F) == 0
    poly = S.Poly(F, s, x, y, v)
    assert min(weight(t) for t, a in poly.terms()) == 6
    low = sum(a*s**i*x**j*y**k*v**l for (i, j, k, l), a in poly.terms()
              if weight((i, j, k, l)) == 6)
    assert S.expand(low-6*(3*x*x+3*x*y/2+y*y+v*v-y*v)+c*s**3) == 0
    return {t: rational(-a/6) for t, a in poly.terms() if t != (0, 0, 0, 2)}


def choose(n, k):
    return comb(n, k) if n >= 0 else (-1)**k * comb(k-n-1, k)


@cache
def coefficient(n, r, k):
    return choose(n, k) * r**k


@cache
def product(a, b, c, d):
    """Coefficients through degree 19 of the four shifted factors."""
    out = [1]+[0]*19
    for m, r in zip((a, b, c, d), (fmpq(-1, 3), fmpq(-1, 2), fmpq(1, 3), fmpq(1, 6))):
        if m == 0:
            continue
        co = [coefficient(m, r, k) for k in range(20)]
        out = [sum(out[i]*co[k-i] for i in range(k+1)) for k in range(20)]
    return out


class Jets:
    def __init__(self, eq):
        self.eq = eq
        self.rows = sorted(terms(39), key=lambda t: (weight(t), t))
        self.index = {t: i for i, t in enumerate(self.rows)}

    @cache
    def reduce(self, t):
        if weight(t) > 39:
            return {}
        if t[3] <= 1:
            return {self.index[t]: 1}
        out = defaultdict(int)
        i, j, k, l = t
        for (a, b, c, d), coeff in self.eq.items():
            key = i+a, j+b, k+c, l+d-2
            for nr, sub in self.reduce(key).items():
                out[nr] += sub*coeff
        return {nr: val for nr, val in out.items() if val}

    def column(self, col):
        a, b, c, d, e, f = col
        base = 19-sum(col)
        u, r = a-b+e, c+e
        out = defaultdict(int)
        wt = (39-2*base)//3
        for i in range(wt+1):
            for j in range(min(wt-i, r)+1):
                for k in range(min(wt-i-j, d)+1):
                    mul = choose(u, i)*choose(r, j)*choose(d, k)
                    if not mul:
                        continue
                    coef = product(u-i, b, r-j, d-k)
                    for h in range((39-2*base-3*(i+j+k))//2+1):
                        if not coef[h]:
                            continue
                        t = base+h, i, j, k
                        for idx, rat in self.reduce(t).items():
                            out[idx] += mul*coef[h]*rat
        return [out[i] for i in range(len(self.rows))]


def clear(row):
    den = fmpz(1)
    for x in row:
        if x:
            den = den.lcm(fmpq(x).denominator)
    return [(x*den).numerator if x else 0 for x in row]


def pivots(mat):
    r, n = mat.rref()
    piv = []
    for i in range(n):
        col = piv[-1]+1 if piv else 0
        while not r[i, col]:
            col += 1
        piv.append(col)
    return piv


def over_prime(a, p):
    a = fmpq(a)
    return int(a.numerator)*pow(int(a.denominator), -1, p) % p


def leading_terms(jet, p):
    """Find the pivots mod p, then solve and verify every row over Q."""
    cols = list(sections(19))
    rows = len(list(terms(38)))
    assert (len(cols), rows) == (1223, 1274)
    raw = list(zip(*(jet.column(c) for c in cols)))
    mat = [clear(row) for row in raw[:rows]]
    mod = nmod_mat([[int(x) % p for x in row] for row in mat], p)
    pc, pr = pivots(mod), pivots(mod.transpose())
    free = [i for i in range(len(cols)) if i not in pc]
    assert len(free) == 7

    def submat(ids, keys):
        return fmpz_mat([[mat[i][k] for k in keys] for i in ids])

    sol = submat(pr, pc).solve(submat(pr, free))
    assert submat(range(rows), pc)*sol == submat(range(rows), free)
    # Use the original unscaled rows for the weight-39 part.
    from flint import fmpq_mat

    def leading(keys):
        return fmpq_mat([[row[k] for k in keys] for row in raw[rows:]])

    lead = leading(pc)*sol-leading(free)
    result = []
    for i, t in enumerate(jet.rows[rows:]):
        coeffs = [lead[i, h] for h in range(len(free))]
        if not any(coeffs):
            continue
        assert allowed(t)
        result.append((t, [over_prime(a, p) for a in coeffs]))
    return result


def allowed(t):
    i, j, _, _ = t
    return j >= 7 or (i >= 3 and j >= 3) or i >= 6


def certificate(k):
    p = 100003
    assert S.isprime(p)
    jet = Jets(equation(S.Rational(k, 36)))
    lead = leading_terms(jet, p)
    jet.reduce.cache_clear()
    eq = [(t, over_prime(co, p)) for t, co in jet.eq.items() if weight(t) == 6]
    mult = graded(24)
    target = [t for t in graded(63) if allowed(t)]
    assert len(mult) == 45 and len(target) == 233
    idx = {t: i for i, t in enumerate(target)}
    products = []
    for t in mult:
        tmp = [[0]*len(target) for _ in range(7)]
        for (a, b, c, d), values in lead:
            i, j, l, r = a+t[0], b+t[1], c+t[2], d+t[3]
            if r <= 1:
                for h, val in enumerate(values):
                    tmp[h][idx[i, j, l, r]] += val
            else:
                for (g, y, z, w), co in eq:
                    for h, val in enumerate(values):
                        tmp[h][idx[i+g, j+y, l+z, w]] += co*val
        products.extend(tmp)
    assert nmod_mat(products, p).rank() == len(target)
    print(f"36f = {k:3d}   rational kernel 7   product rank 233", flush=True)


if __name__ == "__main__":
    for k in ([int(sys.argv[1])] if len(sys.argv) > 1 else range(9, -37, -1)):
        certificate(k)
