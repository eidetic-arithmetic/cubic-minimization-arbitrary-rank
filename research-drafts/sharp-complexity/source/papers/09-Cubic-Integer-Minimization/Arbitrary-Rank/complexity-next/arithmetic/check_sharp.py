"""Exact checks for the new identities in sharp.md. Requires python-flint.

The examples test the linear algebra and polynomial identities, not the deep
input theorems. In particular the formal digit example may use characteristic
two independently of the large prime in the arithmetic application.
"""
from math import prod
from random import Random

from flint import fmpz_mat, nmod_mpoly_ctx, nmod_poly


def determinant(rows):
    return int(fmpz_mat(rows).det()) if rows else 1


def leading(matrix, j):
    return [row[:j] for row in matrix[:j]]


def echelon(matrix):
    # The output is lower triangular. Columns are indexed starting at 0.
    n = len(matrix)
    delta = [determinant(leading(matrix, j)) for j in range(n + 1)]
    assert all(delta)
    b = [[0]*n for _ in range(n)]
    for j in range(n):
        b[j][j] = delta[j]
        for h in range(j):
            minor = leading(matrix, j)
            for i in range(j):
                minor[i][h] = matrix[i][j]
            b[h][j] = -determinant(minor)
    lower = (fmpz_mat(matrix)*fmpz_mat(b)).tolist()
    lower = [list(map(int, row)) for row in lower]
    for i, row in enumerate(lower):
        assert row[i] == delta[i+1] and not any(row[i+1:])
    return b, lower, delta


def check_minors():
    rng = Random(26)
    count = 0
    for n in range(2, 10):
        for _ in range(12):
            r = [[rng.randrange(-8, 9) for _ in range(n)] for _ in range(n)]
            if not all(determinant(leading(r, j)) for j in range(1, n+1)):
                continue
            _, lower, d = echelon(r)
            for k in range(1, n):
                missing = [row[:k]+row[k+1:] for row in lower]
                common = prod(d[:k])*prod(d[k+2:])
                for i in range(k+1):
                    pivot = [r[j][:k] for j in range(k+1) if i != j]
                    assert determinant(missing[:i]+missing[i+1:]) == common*determinant(pivot)
                    count += 1
    print("Deleted-column minors:", count)


def check_projection():
    # W_2 over a polynomial ring in characteristic two. Digit degrees in a
    # single Witt indeterminate are 1/2, 1. Keep all expressions formal.
    n = 4
    ctx = nmod_mpoly_ctx.get(tuple(f"x{i}" for i in range(2*n)), 2)
    variables = ctx.gens()
    zero = ctx.constant(0)
    z = list(zip(variables[::2], variables[1::2]))
    r = [[1, 1, -1, 2], [1, 2, 0, 1], [-1, 0, 3, -2], [2, 1, -2, 7]]
    b, lower, _ = echelon(r)

    def add(x, y):
        return x[0]+y[0], x[1]+y[1]+x[0]*y[0]

    def scale(a, x):
        return (a % 2)*x[0], (a % 2)*x[1]+((a//2) % 2)*x[0]**2

    def apply(matrix, vector):
        out = []
        for row in matrix:
            total = zero, zero
            for a, x in zip(row, vector):
                total = add(total, scale(a, x))
            out.append(total)
        return out

    def psi(values):
        return prod(y+x**2 for x, y in values)

    raw = psi(apply(r, z))
    assert raw
    projected_cases = after_needed = 0
    for rates in ((-4, -1, 0, 3), (-3, -2, -1, 0), (2, 2, 7, 7)):
        for k in range(1, n):
            gap = rates[k]-rates[k-1]
            if gap == 0:
                continue
            bound = 2*sum(rates)-gap

            def project(poly):
                low = {}
                for powers, coeff in poly.terms():
                    wt = sum(rates[i]*(powers[2*i]+2*powers[2*i+1]) for i in range(n))
                    if wt <= bound:
                        low[powers] = int(coeff)
                return ctx.from_dict(low)

            y = z.copy()
            y[k] = zero, zero
            inputs = apply(b, y)
            assert apply(lower, y) == apply(r, inputs)
            lhs = psi(apply(lower, y))
            assert lhs
            args = [a for w in inputs for a in w]
            rhs = project(raw).compose(*args)
            assert lhs == raw.compose(*args)
            assert project(lhs) == lhs == project(rhs)
            assert not project((raw-project(raw)).compose(*args))
            projected_cases += 1
            after_needed += int(lhs != rhs)
    assert after_needed
    print("Formal Witt projections:", projected_cases, "requiring final projection:", after_needed)


def check_interpolation():
    count = 0
    for p in (3, 5, 7):
        x = nmod_poly([0, 1], p)
        for d in range(1, p+1):
            for length in (1, 2, 4, 7, 18):
                result = nmod_poly([], p)
                for i in range(d):
                    target = (x-i)**length
                    b = prod(((x-j)**length for j in range(d) if j != i),
                             start=nmod_poly([1], p))
                    unit, inv, _ = b.xgcd(target)
                    assert unit == 1
                    result += (inv % target)*b
                assert result == 1
                count += 1
    print("Binary interpolation certificates:", count)


def check_inverse():
    count = 0
    for p in (2, 3, 5, 7):
        for ell in range(1, 6):
            modulus = p**ell
            for u in range(modulus):
                a = pow(u, p**(ell-1), modulus)
                inverse = sum((-1)**i*a**(ell-1-i)*(u-a)**i for i in range(ell))
                assert (inverse*u-a**ell) % modulus == 0
                count += 1
    print("Truncated Witt identities:", count)


if __name__ == "__main__":
    check_minors()
    check_inverse()
    check_interpolation()
    check_projection()
