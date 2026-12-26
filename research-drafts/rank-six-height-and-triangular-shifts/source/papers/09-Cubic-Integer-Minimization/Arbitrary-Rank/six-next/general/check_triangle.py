"""Exact local calculations for triangle.md. Python 3 and SymPy.

The character tests use the prime field at 13 for independent examples of
the ranks. The energy and chord formulas are polynomial identities in
characteristic zero.
"""

from itertools import combinations, product

import sympy as S


indices = range(3)
P = S.symbols("P0:3")
M = S.symbols("M0:3")
tau = S.symbols("t0:3")
d = S.symbols("d0:3")
k = S.symbols("k0:3")
X = P + M
g = [d[i - 1] - d[i] - d[(i + 1) % 3] for i in indices]
T, z = S.symbols("T z")


def norm(p, m, q):
    return p**3 + m**3 + q**3 - 3 * p * m * q


def determinant(p, m):
    return S.prod(p) + 2 * S.prod(m) - sum(
        p[i] * m[(i + 1) % 3] ** 2 for i in indices
    )


def test_energy():
    physical = [x + T for x in X]
    predicted = actual = 0
    for i in indices:
        j = (i + 1) % 3
        actual += k[i] * norm(P[i] - tau[i], M[i], P[j])
        actual += d[i] * (P[i] * M[j] - M[i] * M[i - 1])
        mid = M[i] - (P[i] + P[j]) / 2
        predicted += (
            S.Rational(9, 4) * k[i] * (P[j] - P[i] + tau[i]) ** 2
            + 3 * k[i] * (mid + tau[i] / 2) ** 2 + g[i] * mid
        )
    assert S.expand(actual.xreplace(dict(zip(X, physical))) - predicted * T - actual) == 0
    inv = S.symbols("i0:3")
    val = -sum(g[i] ** 2 * inv[i] / 12 + g[i] * tau[i] / 2 for i in indices)
    # T^2 in the square-completed cost lives on the visible six lines.
    colors = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (1, 2)]
    coeffs = {}
    for exps, coef in S.Poly(val, tau + d).terms():
        color = tuple(sum(e * t for e, t in zip(exps, col)) % 3 for col in zip(*colors))
        word = S.prod(x**e for x, e in zip(tau + d, exps))
        coeffs[color] = coeffs.get(color, 0) + coef * word
    cross = S.Matrix(tau).cross(S.Matrix(d))
    for i, color in enumerate([(2, 2), (1, 2), (2, 1)]):
        assert S.expand(coeffs[color] - cross[i] / 2 + sum(inv) * d[i] ** 2 / 12) == 0


def reduce_omega(x):
    return S.rem(S.expand(x), z**2 + z + 1, z)


def test_planes():
    p, q, r = P
    det = determinant(P, (-p - q, -q - r, -z**2 * r - z * p))
    assert S.expand(det.subs(z, 1) + 3 * (p + q + r) * (p * q + p * r + q * r)) == 0
    assert reduce_omega(det.subs({p: 1, q: 1, r: 0}) + 3 * z) == 0
    marks = [(0, i, j) for i, j in product(indices, repeat=2)]
    planes = {}
    for triple in product(indices, repeat=3):
        hits = {p for p in marks if all(
            (triple[i] + p[(i + 1) % 3] - p[i]) % 3 for i in indices)}
        assert len(hits) == (2 if sum(triple) % 3 == 0 else 3)
        planes[triple] = hits
    counts = {1: 0, 2: 0}
    for a, b in combinations(marks, 2):
        n = sum(a in hits and b in hits for hits in planes.values())
        assert n == (1 if len({(x - y) % 3 for x, y in zip(a, b)}) == 3 else 2)
        counts[n] += 1
    assert counts == {1: 9, 2: 27}


def test_chords():
    F = S.Matrix([norm(P[i], M[i], P[(i + 1) % 3]) for i in indices] +
                 [determinant(P, M)])
    J = F.jacobian(X)
    w_list = [(1, z**i, z**j) for i, j in product(indices, repeat=2)]
    for w in w_list[1:]:
        q = [a**2 for a in w]
        point = q + [w[i] * w[(i + 1) % 3] for i in indices]
        mat = J.xreplace(dict(zip(X, [1 + x for x in point]))).applyfunc(reduce_omega)
        distinct = len({reduce_omega(x) for x in w}) == 3
        for i in indices:
            j = (i + 1) % 3
            row = S.zeros(1, 6)
            if reduce_omega(q[i] - q[j]) != 0:
                for col in (i, j, i + 3):
                    row[col] = 9 * point[col]
            assert all(reduce_omega(x) == 0 for x in mat[i, :] - row)
        # Nonzero minors after reduction certify the lower rank bound.
        assert S.polys.matrices.DomainMatrix.from_Matrix(
            mat.subs(z, 3)).convert_to(S.GF(13)).rank() == (4 if distinct else 3)
        for r in indices:
            for i in indices:
                j = (i + 1) % 3
                diff = (q[j] - q[i]) * (1 - (q[j] + q[i]) * w[r])
                assert (reduce_omega(diff) != 0) == (reduce_omega(q[j] - q[i]) != 0)
            if distinct:
                assert reduce_omega(1 - w[r] ** 2 * w[(r + 1) % 3]) != 0
    # The nine distinct characters in the coefficient comparison.
    characters = set()
    for i, j in [(0, 0), (1, 0), (0, 1)]:
        for h in indices:
            characters.add(((i + h) % 3, (j + h) % 3))
    assert len(characters) == 9


if __name__ == "__main__":
    test_energy()
    test_planes()
    test_chords()
    print("Energy projections, 27 planes, 36 secants and character tests passed.")
