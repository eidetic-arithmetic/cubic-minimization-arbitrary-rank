"""Fixed-constraint extension. Exact Schur complements, integral lifts and both penalties.

Uses SymPy for rational matrices and polynomials. A positive slack floor and a
mixed nonintegral projection are intentional. No historical checker is imported.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import product
from math import isqrt, lcm
from random import Random
from typing import Iterable

from sympy import Matrix, Poly, Rational, Symbol, ceiling, expand, eye, zeros

Y = Symbol("y")
RNG = Random(280126)


def norm(xs: Iterable):
    return sum(x * x for x in xs)


@dataclass
class Guard:
    # x^T A x + b^T x + c <= h t, all lattice coordinates integral.
    A: Matrix
    b: Matrix
    c: int
    h: int

    def __post_init__(self):
        A = self.A
        self.n = A.rows
        assert self.n >= 2 and A.is_symmetric() and A.is_positive_definite
        delta, x0 = min((int(-self.raw(Matrix(x)) % self.h), x)
                        for x in product(range(self.h), repeat=self.n))
        self.delta, self.x0 = delta, Matrix(x0)
        self.t0 = (self.raw(self.x0) + delta) / self.h
        assert self.t0.is_Integer
        self.l = self.b + 2 * A * self.x0
        a = A[:2, :2]
        C = a.inv() * A[:2, 2:]
        self.e = lcm(1, *(int(t.q) for t in C))
        self.P = self.e * eye(2).row_join(C)
        self.D = a / self.e**2
        self.S = A[2:, 2:] - C.T * a * C
        self.N = self.e * self.h
        self.weight = self.e**2 * int(ceiling(a.trace() / a.det()))
        assert all(t.is_Integer for t in self.P)
        assert self.weight >= 1 and (self.weight * self.D - eye(2)).is_positive_semidefinite
        assert all(t.is_Integer for t in self.weight * self.D)
        assert self.P.T * self.D * self.P + Matrix.diag(zeros(2), self.S) == A
        assert self.n == 2 or self.S.is_positive_definite

    def raw(self, x):
        return x.dot(self.A * x + self.b) + self.c

    def lift(self, X, M):
        # Divisibility must hold coefficient by coefficient for the section.
        values = [X, M] + [0] * (self.n - 2)
        for f in values:
            Poly(expand(Rational(1, self.N) * f), Y, domain="ZZ")
        u = Matrix(values) / self.e
        t = expand((u.dot(self.A * u + self.l)) / self.h)
        Poly(t, Y, domain="ZZ")
        assert self.P * u == Matrix([X, M])
        assert expand(self.h * (t + self.t0) - self.raw(u + self.x0)) == self.delta
        return u, t

    def table(self, u, t, w, Z):
        """Evaluate the *cubic* and its residual expansion on the same data."""
        X, M = self.P * u
        H = self.h * t - self.l.dot(u)
        slack = expand(self.h * (t + self.t0) - self.raw(u + self.x0) - self.delta)
        diff = u[2:, :].dot(self.S * u[2:, :]) if self.n > 2 else 0
        a, b, _, c = self.D
        raw = (H * norm(w) + sum(a * p*p + 2*b*p*q + c*q*q
                                 - 2*z*((a*X+b*M)*p+(b*X+c*M)*q)
                                 for z, (p, q) in zip(w, Z, strict=True)))
        errors = [(p-X*z, q-M*z) for z, (p, q) in zip(w, Z, strict=True)]
        expanded = (slack + diff) * norm(w) + sum(
            a*p*p + 2*b*p*q + c*q*q for p, q in errors)
        assert expand(raw - expanded) == 0
        value = expand(self.weight * raw)
        if not value.has(Y):
            assert slack >= 0 and diff >= 0
            assert value.is_Integer and expand(value - sum(p*p+q*q for p, q in errors)) >= 0
        return value


def guards():
    return [
        Guard(eye(2), Matrix([0, 0]), 0, 1),
        Guard(Matrix([[2, 1], [1, 4]]), Matrix([3, -1]), 4, 7),
        Guard(Matrix([[2, 1, 1], [1, 3, -1], [1, -1, 4]]), Matrix([1, 2, 1]), 1, 5),
        Guard(6 * Matrix([[3, 1, 0], [1, 2, 1], [0, 1, 4]]), Matrix([6, -3, 0]), 1, 3),
        Guard(Matrix([[4, 1, 0, 1], [1, 5, 1, 2], [0, 1, 2, 0], [1, 2, 0, 6]]),
              Matrix([-4, 5, 3, 2]), -3, 4),
    ]


def sample(g, repetitions):
    for _ in range(repetitions):
        u = Matrix([RNG.randint(-40, 40) for _ in range(g.n)])
        t = ceiling(g.raw(g.x0 + u) / g.h) - g.t0 + RNG.randint(0, 3)
        w = [1] + [RNG.randint(-17, 17) for _ in range(5)]
        Z = [(RNG.randint(-27, 27), RNG.randint(-27, 27)) for _ in w]
        g.table(u, t, w, Z)


def circuit(g, a, *, zero):
    """Build complete rows for a1=a2^2 and a3=1. The square input is a1."""
    assert a[0] == a[1]**2 and a[2] == 1
    b = [1] + list(a)
    if zero:
        b.append(norm(a))
    N, d = g.N, len(b)-1
    pairs = list(product(range(1, d+1), repeat=2))
    v = {("b", i): x for i, x in enumerate(b)}
    for i, j in pairs:
        v["c", i, j] = b[i]*b[j]
    D = list(v)
    S2 = norm(v[s] for s in D[1:] if not zero or s != ("c", d, d))
    K = 256*N*(d+1) if zero else 64*N*(d+1)
    z = None if zero else K*K*S2 - Y
    X = N*(b[-1]**2 if zero else z)
    m = 32*N if zero else 1
    R = m*X
    length = 2*d if zero else d
    edges = []
    for i in range(d+1):
        prev = ("b", i)
        for j in reversed(range(length)):
            k = (j//2 if zero else j)+1
            digit = None if zero and j % 2 else (("c", i, k) if i else ("b", k))
            idx = ("h", i, j)
            v[idx] = expand(R*v[prev] + N*v.get(digit, 0))
            edges.append((idx, digit, prev))
            prev = idx
    M = v["h", 0, 0]
    if not zero:
        for s in D:
            v["l", s] = expand(X * v[s])
            edges.append((("l", s), None, s))
    assert len(v) == 3*d*d+3*d+(1 if zero else 2)
    p = {s: expand(M*val) for s, val in v.items()}
    U = {s: expand(X*val) for s, val in v.items()}
    V = {s: expand(X*val) for s, val in p.items()}
    W = {s: expand(M*val) for s, val in p.items()}
    grid, t = g.lift(X, M)
    w = list(v.values()) + list(p.values())
    Z = [(U[s], p[s]) for s in v] + [(V[s], W[s]) for s in v]
    # At symbolic inputs use the independent row-by-row cubic expansion in
    # the polynomial ring ZZ[y]. Check all entries, not sampled targets.
    if zero:
        T = g.table(grid, t, w, Z)
    else:
        T = 0
        for j, (slot, (a1, a2)) in enumerate(zip(w, Z, strict=True)):
            assert expand(a1-X*slot) == 0 and expand(a2-M*slot) == 0
            if j in (0, len(v)-1, len(w)-1):
                T += g.table(grid, t, [slot], [(a1, a2)])
            Poly(a1, Y, domain="ZZ")
            Poly(a2, Y, domain="ZZ")
    assert T == 0
    residuals = []
    for idx, digit, s in edges:
        residuals.extend([v[idx] - N*v.get(digit, 0) - m*U[s],
                          p[idx] - N*p.get(digit, 0) - m*V[s]])
    for i in range(d+1):
        h, bi = ("h", i, 0), ("b", i)
        end = ("h", i, length-1) if zero else ("l", bi)
        residuals.extend([v[h]-p[bi], p[end]-m*U[h]])
    if zero:
        c = ("c", d, d)
        residuals.extend([N*v[c]-U["b", 0], N*p[c]-V["b", 0],
                          b[d]-sum(v["c", i, i] for i in range(1, d)),
                          U["b", d]-sum(U["c", i, i] for i in range(1, d))])
        read = U
    else:
        read = {s: v["l", s] for s in D}
        residuals.extend([X-N*z, read["b", 1]-a[0]*read["b", 0]])
    residuals.extend([read["b", 1]-read["c", 2, 2], read["b", 3]-read["b", 0]])
    assert all(expand(x) == 0 for x in residuals)
    if zero:
        assert N*(K*K*T+S2-b[d])-2*X*(1+b[d]) == 0
        assert g.table(grid, t+1, w, Z) == g.weight*g.h*norm(w)
    else:
        assert expand(K*K*(T+S2)-z) == Y
        assert Poly(W["h", 0, 0], Y).degree() == 3*d
        assert Poly(t, Y).degree() == 2*d


def margins(N):
    # Strict comparisons made without floating point or a square root estimate.
    count = 0
    for d in (2, 3, 8, 21):
        K = 64*N*(d+1)
        for z in [*range(1, 65), K*K//2, K*K, 2**211+11]:
            B = isqrt(2*z)//K
            X = N*z-B
            assert X >= 1 and 2*X >= N*z
            assert 2*(2+d*(N+2))*B < X
            assert 2*(N+3+X)*B < X**d and 3*B < X and B*B+B < X
            count += 1
        for x in [*range(1, 65), 2**211+11]:
            R = 32*N*x
            e = Rational(5*x, 256*N)
            assert 2*(2*e+(5*N*x+(1+32*N)*e)*((R**(2*d)-1)//(R-1))) < R**(2*d)
            assert 2*((35+32*x)*N*e) < R**(2*d)
            assert (2+32*N)*e < R and 5*x+25*x*x < R*R
            count += 1
    return count


if __name__ == "__main__":
    gs = guards()
    assert any(g.delta for g in gs) and any(g.e > 1 for g in gs)
    assert any(any(g.x0) for g in gs)
    for g in gs:
        sample(g, 100)
        for i in (-2, 0, 1):
            circuit(g, (i*i, i, 1), zero=True)
        circuit(g, (4, -2, 1), zero=False)
    print("Projection denominator, step, minimum slack", [(g.e, g.N, g.delta) for g in gs])
    print("500 noisy tables, 15 full zero lifts, 5 polynomial sections, margins", sum(margins(g.N) for g in gs))
