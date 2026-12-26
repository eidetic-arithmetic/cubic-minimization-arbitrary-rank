"""Exact checks of all flags in the sharp example and the inverse estimate."""
from itertools import combinations
from math import comb, prod


def basis(n, t):
    q = t-1
    nu = comb(n, 2)
    # Columns of the measured lattice before real scaling.
    V = [[comb(j, k)*t**j*q**k for k in range(n)] for j in range(n)]
    assert prod(V[j][j] for j in range(n)) == (t*q)**nu
    x = [t**i for i in range(n)]
    assert [row[0] for row in V] == x
    for j in range(n):
        for k in range(n):
            assert V[j][k] % t**j == 0
            diff = sum((-1)**(j-i)*comb(j, i)*V[i][k] for i in range(j+1))
            assert diff == comb(j, k)*t**k*q**j
            deriv = 0 if j < k else comb(j, k)*t**(j-k)
            assert V[j][k] == (t*q)**k*deriv
    # Real determinant equals q^nu. The unscaled difference matrix is unimodular.
    assert prod(V[i][i] // t**i for i in range(n)) == q**nu
    for i in range(n):
        for j in range(i+1):
            assert sum(comb(i, k)*(-1)**(k-j)*comb(k, j)
                       for k in range(j, i+1)) == int(i == j)


def gaps(n):
    nu = comb(n, 2)
    # The weighted sum contains one separate copy of any two distinct gaps.
    weights = list(range(n-1, 0, -1))
    assert sum(weights) == nu
    for size in (1, 2):
        for indexes in combinations(range(n-1), size):
            rest = [x-(i in indexes) for i, x in enumerate(weights)]
            assert min(rest) >= 0 and sum(rest) == nu-size
            assert (nu-1)-sum(rest) == size-1


if __name__ == "__main__":
    for n in range(2, 14):
        gaps(n)
        for m in (2, 3, 4, 7, 13, 32, 60):
            basis(n, 2**m)
    print("84 power-curve lattice bases and all one- and two-gap bounds checked")
