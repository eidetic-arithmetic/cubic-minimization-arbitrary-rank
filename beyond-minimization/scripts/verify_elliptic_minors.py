"""Zero-dependency exact verifier for Theorem 6.3 Step 3 (elliptic marking minors).

Uses only Python's standard library (`fractions.Fraction` over Q(i) and exact
modular elimination over F_1009) to independently reproduce every finite numeric
and rank certificate in Step 3 of Theorem 6.3:
  1. On (p_0, ..., p_4) = (0, 1+5i, 1-5i, -2+4i, -2-4i) with s*_{ij} = (p_i - p_j)^{-2},
     the 10 x 10 collinearity matrix M over Q(i) has rank 9 (nullity 1).
  2. Normalizing the kernel by t_{012} = 1, the Hessian of H_0 in real coordinates
     (X_1, X_2, X_3, X_4) = (u+iv, u-iv, w+iz, w-iz) is real symmetric with exact
     positive leading principal minors:
       2, 4, 147381554232/41164757881, 30990003266939047437312/42363432285033790254025.
  3. Reducing modulo p = 1009 (with i = 469, 469^2 = -1 mod 1009), each of the four
     239 x 243 weighted-kernel matrices B_1, ..., B_4 has rank 238, and the cumulative
     leading-jet images sum_{j <= l} Lambda(ker B_j) have ranks 5, 8, 9, 10 (each
     annihilating the exact curve-jet vector).
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


class QI:
    """Exact Gaussian rational a + b*i with a, b in Q."""

    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re = Fraction(re)
        self.im = Fraction(im)

    def __add__(self, o):
        o = o if isinstance(o, QI) else QI(o)
        return QI(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        o = o if isinstance(o, QI) else QI(o)
        return QI(self.re - o.re, self.im - o.im)

    def __neg__(self):
        return QI(-self.re, -self.im)

    def __mul__(self, o):
        o = o if isinstance(o, QI) else QI(o)
        return QI(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __truediv__(self, o):
        o = o if isinstance(o, QI) else QI(o)
        nrm = o.re * o.re + o.im * o.im
        if nrm == 0:
            raise ZeroDivisionError("division by zero in Q(i)")
        return QI((self.re * o.re + self.im * o.im) / nrm,
                  (self.im * o.re - self.re * o.im) / nrm)

    def __pow__(self, e):
        if e < 0:
            return QI(1) / (self ** (-e))
        res, base = QI(1), self
        while e:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def __eq__(self, o):
        o = o if isinstance(o, QI) else QI(o)
        return self.re == o.re and self.im == o.im

    def __hash__(self):
        return hash((self.re, self.im))

    def is_zero(self):
        return self.re == 0 and self.im == 0

    def __repr__(self):
        return f"QI({self.re}, {self.im})"


PAIRS = list(combinations(range(5), 2))
TRIPLES = list(combinations(range(5), 3))
P = 1009
MONOMIALS = list(product(range(3), repeat=5))
LEAD = [(2,) + v for v in product(range(3), repeat=4) if sum(v) == 2]
LEAD.append((1, 0, 0, 0, 0))


def rref_qi(rows):
    """Row echelon form over Q(i); returns dict {pivot_col: normalized_row}."""
    pivots = {}
    for row in rows:
        w = list(row)
        for j in range(len(w)):
            if w[j].is_zero():
                continue
            if j not in pivots:
                inv = QI(1) / w[j]
                pivots[j] = [v * inv for v in w]
                break
            s = w[j]
            r = pivots[j]
            for k in range(j, len(w)):
                w[k] = w[k] - s * r[k]
    return pivots


def kernel_qi(rows, n):
    pivots = rref_qi(rows)
    basis = []
    for f in range(n):
        if f in pivots:
            continue
        v = [QI(0)] * n
        v[f] = QI(1)
        for j in sorted(pivots, reverse=True):
            acc = QI(0)
            for k in range(j + 1, n):
                if not v[k].is_zero() and not pivots[j][k].is_zero():
                    acc = acc + pivots[j][k] * v[k]
            v[j] = -acc
        for row in rows:
            dot = QI(0)
            for a, b in zip(v, row):
                dot = dot + a * b
            assert dot.is_zero()
        basis.append(v)
    return basis


def det_q(mat):
    """Exact determinant of a Fraction matrix via Gaussian elimination."""
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    sign = 1
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
    return det * sign


def rational_check():
    """Exact Q(i) rank-9 check and positive leading principal minors of H_0."""
    z = [QI(0), QI(1, 5), QI(1, -5), QI(-2, 4), QI(-2, -4)]
    c = [[(z[i] - z[j]) ** (-2) if i != j else QI(0) for j in range(5)] for i in range(5)]
    assert all(len(set(row)) == 5 for row in c)

    M = []
    for i, j in PAIRS:
        row = []
        for t in TRIPLES:
            if i in t and j in t:
                s = QI(0)
                for k in t:
                    if k != i and k != j:
                        s = s + (c[i][k] - c[j][k])
                row.append(s)
            else:
                row.append(QI(0))
        M.append(row)

    # Verify collinearity left-kernel vector l_ij = (z_i - z_j)^{-3}.
    left = [(z[i] - z[j]) ** (-3) for i, j in PAIRS]
    for col in range(len(TRIPLES)):
        acc = QI(0)
        for r in range(len(PAIRS)):
            acc = acc + left[r] * M[r][col]
        assert acc.is_zero()

    basis = kernel_qi(M, len(TRIPLES))
    assert len(basis) == 1, f"expected nullity 1, got {len(basis)}"
    table = dict(zip(TRIPLES, basis[0]))

    # Normalize by t_{012} = 1; form H_0 and transform to real coordinates (u, v, w, z).
    H = [[QI(0) if i == j else table[tuple(sorted((0, i, j)))]
          for j in range(1, 5)] for i in range(1, 5)]
    R = [
        [QI(1), QI(0, 1), QI(0), QI(0)],
        [QI(1), QI(0, -1), QI(0), QI(0)],
        [QI(0), QI(0), QI(1), QI(0, 1)],
        [QI(0), QI(0), QI(1), QI(0, -1)],
    ]
    # B = R^T * H * R / H[0][1]
    HR = [[sum((H[i][k] * R[k][j] for k in range(4)), QI(0)) for j in range(4)] for i in range(4)]
    B_qi = [[sum((R[k][i] * HR[k][j] for k in range(4)), QI(0)) / H[0][1]
             for j in range(4)] for i in range(4)]
    for i in range(4):
        for j in range(4):
            assert B_qi[i][j] == B_qi[j][i], "B must be symmetric"
            assert B_qi[i][j].im == 0, f"B[{i}][{j}] not rational: {B_qi[i][j]}"
    B = [[B_qi[i][j].re for j in range(4)] for i in range(4)]

    minors = [det_q([row[:k] for row in B[:k]]) for k in range(1, 5)]
    expected = [
        Fraction(2),
        Fraction(4),
        Fraction(147381554232, 41164757881),
        Fraction(30990003266939047437312, 42363432285033790254025),
    ]
    assert minors == expected, f"minor mismatch: {minors} != {expected}"
    assert all(m > 0 for m in minors)
    print("Q(i) check passed: rk(M) = 9, leading principal minors of H_0 =",
          [str(m) for m in minors])


def reduction_mod(rows, p=P):
    """Normalized row echelon form over F_p."""
    pivots = {}
    for row in rows:
        w = [v % p for v in row]
        for j in range(len(w)):
            if not w[j]:
                continue
            if j not in pivots:
                s = pow(w[j], -1, p)
                pivots[j] = [(v * s) % p for v in w]
                break
            s = w[j]
            r = pivots[j]
            for k in range(j, len(w)):
                w[k] = (w[k] - s * r[k]) % p
    return pivots


def kernel_mod(rows, n, p=P):
    pivots = reduction_mod(rows, p)
    basis = []
    for f in range(n):
        if f in pivots:
            continue
        v = [0] * n
        v[f] = 1
        for j in sorted(pivots, reverse=True):
            v[j] = (-sum(x * y for x, y in zip(v, pivots[j]))) % p
        assert all(sum(x * y for x, y in zip(v, row)) % p == 0 for row in rows)
        basis.append(v)
    return basis


def expansion_mod(center, site, b, p=P):
    """Coefficient row for X_site^{b_site} times shifted monomial mod p."""
    return [
        0 if a[site] != b[site] else
        prod(comb(x, y) * pow(c, x - y, p) if x >= y else 0
             for x, y, c in zip(a, b, center)) % p
        for a in MONOMIALS
    ]


def jet_check():
    """Verify rk(B_l) = 238 (l=1..4) and cumulative leading ranks 5, 8, 9, 10 mod 1009."""
    assert all(P % k != 0 for k in range(2, 32))
    i = 469
    assert (i * i) % P == P - 1
    z = [0, 1 + 5 * i, 1 - 5 * i, -2 + 4 * i, -2 - 4 * i]
    c = [[pow(x - y, -2, P) if x != y else 0 for y in z] for x in z]
    assert all(len(set(row)) == 5 for row in c)
    deriv = [(2 * pow(z[j], -3, P)) % P for j in range(1, 5)]

    L = [expansion_mod(c[0], 0, b, P) for b in LEAD]
    leading_vector = [prod(pow(d, k, P) for d, k in zip(deriv, b[1:])) % P for b in LEAD]
    all_leading = []
    for other, expected in enumerate([5, 8, 9, 10], 1):
        h = [2] + [0 if j == other else -1 for j in range(1, 5)]
        rows = [
            expansion_mod(c[j], j, b, P)
            for j in range(5)
            for b in MONOMIALS
            if 3 * b[j] - sum(b) > h[j]
        ]
        basis = kernel_mod(rows, len(MONOMIALS), P)
        assert len(rows) == 239 and len(basis) == 5
        leading = [[sum(x * y for x, y in zip(v, r)) % P for r in L] for v in basis]
        assert len(reduction_mod(leading, P)) == 5
        assert all(sum(x * y for x, y in zip(r, leading_vector)) % P == 0 for r in leading)
        all_leading += leading
        rank = len(reduction_mod(all_leading, P))
        assert rank == expected, f"site {other}: expected combined rank {expected}, got {rank}"
        print(f"F_1009 site l={other}: B_l is 239x243 of rank {len(MONOMIALS) - len(basis)}, "
              f"dim sum_{{j<=l}} Lambda(ker B_j) = {rank}")


if __name__ == "__main__":
    rational_check()
    jet_check()
    print("All Theorem 6.3 Step 3 exact rational and mod-1009 minor checks passed.")
