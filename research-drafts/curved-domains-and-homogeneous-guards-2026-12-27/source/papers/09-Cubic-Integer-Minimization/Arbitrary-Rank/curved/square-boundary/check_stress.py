"""Adversarial exact comparisons for the reference implementation.

Independent finite enumeration uses only the displayed sums of squares.
No matrix or root routine from the optimizer is used for the reference values.
"""

from itertools import product
from math import isqrt
from random import Random

import sympy as S

from check_solver import check
from one_square import minimize, minimize_parameter

x, t, u, w, v, j = S.symbols("x t u w v j")


def mixed(rng, n):
    """The quartic terms cancel. Both blocks and several shears are active."""
    xs = (x, t, u, w)
    visited = 0
    for i in range(n):
        a, b, c, d, e = (rng.randint(-2, 2) for _ in range(5))
        h, k, l, m = (rng.randrange(-1, 2) for _ in range(4))
        p, s = 1 + (i % 3), rng.randrange(-1, 2)

        def q(X, T, U, W):
            return X*(X-s) - p*T

        def f(X, T, U, W):
            return ((X-a)**2 + (T-b)**2 + (U-c)**2 + (W-d)**2
                    + (U+X*W-e+h*T)**2 - q(X, T, U, W)*W**2
                    + T*(k*W+l*X+m*T+c)**2 - (i % 2)*T*q(X, T, U, W)
                    + int(i % 4 == 3)*T**3)

        # Compute the reference optimum before the unimodular change of variables.
        # X(X-s)>=0 and T>=0, so each of the four coordinate squares is bounded.
        cap = f(0, 0, 0, 0)
        r = isqrt(cap)
        best = [cap, cap]
        for z in product(*(range(j0-r, j0+r+1) for j0 in (a, b, c, d))):
            g = q(*z)
            if g <= 0:
                visited += 1
                cost = f(*z)
                best[0] = min(best[0], cost)
                if g == 0:
                    best[1] = min(best[1], cost)
        X = x + h*u + l
        W = w - k*X
        U = u + m*W
        T = t + W + e
        args = (X, T, U, W)
        cost, g = f(*args).expand(), q(*args).expand()
        assert S.Poly(cost, *xs).total_degree() <= 3
        for eq in (False, True):
            result = minimize(cost, g, xs, equality=eq)
            check(result, xs, cost, g, best[eq], True, eq)
    print(f"mixed blocks: {2*n} minima, {visited} feasible points", flush=True)


def triangular(rng, n):
    """Vary Gram degrees, determinant cosets, conditioning order and signed offsets."""
    visited = 0
    for i in range(n):
        a, b, c, d = (rng.randint(-2, 2) for _ in range(4))
        m, k = rng.randint(-1, 1), rng.choice((-1, 1))
        D, E = rng.choice((2, 3)), rng.choice((1, 2))
        pu, pv, pw = 1+i % 3, 1+((i+1) % 4), 1+((i+3) % 5)
        nv, nw = rng.randrange(1, 4), rng.randrange(1, 3)

        def f(J, U, V, W):
            return ((J-a)**2 + (1+J**pu)*(D*U+k*J**nv*V+m*J*W-b)**2
                    + (1+J**pv)*(E*V+J**nw*W-c)**2
                    + (1+J**pw)*(W-d-J**2)**2)

        def around(centre, scale):
            return range(-((r-centre)//scale), (centre+r)//scale+1)

        upper = f(0, 0, 0, 0)
        r = isqrt(upper)
        for J in range(max(0, a-r), a+r+1):
            for W in around(d+J**2, 1):
                for V in around(c-J**nw*W, E):
                    for U in around(b-k*J**nv*V-m*J*W, D):
                        visited += 1
                        upper = min(upper, f(J, U, V, W))
        cost = f(j, u, v, w)
        free = rng.sample([u, v, w], 3)
        result = minimize_parameter(cost, j, free)
        check(result, (j, *free), cost, -j, upper, True)
    print(f"triangular polynomial families: {n} minima, {visited} points", flush=True)


def residues(rng, n):
    """Every real minimum is zero. Only exact integer residues decide coercivity."""
    zeros = visited = 0
    for i in range(n):
        a, b, c = (rng.randrange(-2, 3) for _ in range(3))
        D, E, F = 2+i % 2, 1+((i//2) % 2), 2
        h, k = 1 + i % 3, 1 + ((i+1) % 2)

        def f(J, U, V, W):
            return ((1+J**2)*(D*U+J**h*V+J*W-a)**2
                    + (1+J)*(E*V+J**k*W-b)**2 + (1+J**3)*(F*W-J**2-c)**2)

        bound = f(0, 0, 0, 0)
        upper = bound
        # Clearing denominators in the three triangular equations shows that
        # exact zeros repeat modulo D*E*F. Otherwise the score is at least 1+J.
        for J in range(max(bound, D*E*F)):
            r = isqrt(bound // (1+J))
            for W in range(-((r-J**2-c)//F), (J**2+c+r)//F+1):
                rhs = b-J**k*W
                for V in range(-((r-rhs)//E), (rhs+r)//E+1):
                    rhs_u = a-J**h*V-J*W
                    for U in range(-((r-rhs_u)//D), (rhs_u+r)//D+1):
                        visited += 1
                        upper = min(upper, f(J, U, V, W))
        cost = f(j, u, v, w)
        free = rng.sample([u, v, w], 3)
        result = minimize_parameter(cost, j, free)
        check(result, (j, *free), cost, -j, upper, upper != 0)
        zeros += int(not upper)
    assert 0 < zeros < n
    print(f"constant real minima: {n} integer optima, {zeros} zeros, {visited} points", flush=True)


def singular(rng, n):
    """On the bottom face the vector (1,-X) is a kernel or drift direction."""
    xs = (x, t, w, u)
    for i in range(n):
        a, b, c = (rng.randint(-3, 3) for _ in range(3))
        p = 1 + i % 4
        X, T, W, U = x+w+a, t-u, w, u
        g = X**2-p*T
        cost = (U+X*W-b)**2 - g*W**2 + (T-p*c**2)**2 + (X-p*c)**2
        # Point (p*c,p*c**2,W,b-p*c*W) gives the full zero line.
        for eq, drift in product((False, True), repeat=2):
            f = (cost + int(drift)*W).expand()
            result = minimize(f, g, xs, equality=eq)
            check(result, xs, f, g, -S.oo if drift else 0, False, eq)
    print(f"singular bottom faces: {4*n} flat or unbounded cases", flush=True)


if __name__ == "__main__":
    seed = Random(20261228)
    mixed(seed, 24)
    triangular(seed, 22)
    singular(seed, 8)
    residues(Random(879), 12)
