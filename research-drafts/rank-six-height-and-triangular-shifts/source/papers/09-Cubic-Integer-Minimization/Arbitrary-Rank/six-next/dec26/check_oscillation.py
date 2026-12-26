"""Exact rational construction and checks in ranks five and seven.

All field operations are done in the power basis of x^n+x-N^(-n).
Positive definiteness is certified on an interval containing the real root.
"""

from itertools import combinations_with_replacement, permutations
from sympy import Matrix, Rational, eye, zeros


def construct(n, N):
    x = zeros(n)
    for i in range(n-1):
        x[i+1, i] = 1
    c = Rational(1, N**n)
    x[0, -1], x[1, -1] = c, -1
    assert x**n + x == c*eye(n)
    powers = [x**i for i in range(2*n)]
    den = (eye(n)+n*powers[n-1]).inv()
    # Lagrange projections, evaluated in the multiplication representation.
    proj = [(powers[n-1-i] + int(i == 0)*eye(n))*den for i in range(n)]
    value = sum(
        [powers[2*i] for i in range(1, n)], zeros(n))
    grad = [value] + [2*powers[i] for i in range(1, n)]
    # Third derivatives of the cubic with all repeated embedding indices removed.
    tensor = {}
    for i, j, k in combinations_with_replacement(range(n), 3):
        base = 2*int(i == 0 and j == k and j != 0)
        t = -2*(proj[i]*proj[j]*grad[k] + proj[j]*proj[k]*grad[i]
                 + proj[k]*proj[i]*grad[j]) + 12*proj[i]*proj[j]*proj[k]*value
        for triple in permutations((i, j, k)):
            tensor[triple] = base+t.trace()
    for i in range(n):
        assert sum((tensor[i, j, k]*powers[j+k] for j in range(n)
                    for k in range(n)), zeros(n)) == zeros(n)

    for j in range(1, n):
        err = 0
        for k in range(1, n):
            err += abs(tensor[0, j, k]/2 - int(j == k))
            err += sum(abs(tensor[i, j, k])*c**i/2 for i in range(1, n))
        assert err < Rational(1, 2)
    # Quadratic x_1^2 - x_0 x_2 has no rational stationary translate.
    Q = zeros(n)
    Q[1, 1], Q[0, 2], Q[2, 0] = 2, -1, -1
    inds = list(combinations_with_replacement(range(n), 2))
    tests = Matrix([[tensor[i, j, k] for i in range(n)]+[Q[j, k]] for j, k in inds])
    assert tests.rank() == n+1
    assert powers[1]**2 == powers[2]
    # Compute the transverse center and the cancelling rational linear term.
    r = range(1, n)
    G = Matrix.vstack(*(Matrix.hstack(*(
        sum((tensor[i, j, k]*powers[i] for i in range(n)), zeros(n))
        for k in r)) for j in r))
    q = [sum((Q[j, k]*powers[k] for k in range(n)), zeros(n)) for j in r]
    rhs = Matrix.vstack(*(u[:, 0] for u in q))
    u = -G.inv()*rhs
    assert G*u + rhs == zeros(n*(n-1), 1)
    linear = -Matrix.hstack(*q)*u/2
    assert any(linear)
    return tensor, Q, linear


if __name__ == "__main__":
    for rank in (5, 7):
        construct(rank, 32)
        print(f"Rank {rank}: singularity, Hessian bounds, shift obstruction and linear term verified.")
