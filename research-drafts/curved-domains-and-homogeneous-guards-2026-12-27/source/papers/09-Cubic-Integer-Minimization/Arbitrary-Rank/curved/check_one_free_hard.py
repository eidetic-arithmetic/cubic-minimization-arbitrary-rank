"""Exact arithmetic checks for one-free-hard.md. Standard library only."""

from fractions import Fraction
from itertools import combinations
from math import isqrt
from random import Random


def dot(x, y):
    assert len(x) == len(y)
    return sum(a*b for a, b in zip(x, y))


def sq(x):
    return dot(x, x)


def twice_B(x, Y):
    k = len(x)
    assert len(Y) == k*k
    top = [sum((Y[k*i+j]+Y[k*j+i])*x[j] for j in range(k)) for i in range(k)]
    return top + [a*b for a in x for b in x]


def cubic(x, Y, w, r, H, U, full_minors=False):
    v = x + Y
    k = len(x)
    assert H >= sq(v) + sq(w) + sq(r)
    u, W = w[:k], w[k:]
    # Evaluate the integral cubic directly, in a different order from twice_B.
    coupling = sum((u[i]*x[j]+x[i]*u[j])*Y[i*k+j] + x[i]*W[i*k+j]*x[j]
                   for j in range(k) for i in range(k))
    raw = (H*(1+sq(v))-sq(v+w+r)+U*U-2*U*dot(v, w)
           +3*sq(w)-3*coupling)

    # Multiply (3) by four to keep all its terms integral.
    minors = sq(v)*sq(w)-dot(v, w)**2
    if full_minors:
        assert minors == sum((v[i]*w[j]-v[j]*w[i])**2
                             for i, j in combinations(range(len(v)), 2))
    B2 = twice_B(x, Y)
    terms = (
        4*(H-sq(v+w+r))*(1+sq(v)),
        4*sq(r)*sq(v),
        4*(U-dot(v, w))**2,
        4*minors,
        3*sq([2*a-b for a, b in zip(w, B2)]),
        (sq(x)-2*sq(Y))**2,
        3*(4*sq(x)*sq(Y)-sq(B2[:k])),
    )
    assert min(terms) >= 0 and 4*raw == sum(terms)
    return raw


def noisy(count):
    rng = Random(27122026)

    def row(n):
        return [rng.randint(-12, 12) for _ in range(n)]

    for i in range(count):
        k = 1+i % 6
        x, Y, w, r = row(k), row(k*k), row(k+k*k), row(4)
        H = sq(x+Y+w+r) + i % 9
        U = dot(x+Y, w) + row(1)[0]
        cubic(x, Y, w, r, H, U, full_minors=True)
    return count


def four(n):
    """Small exact four-square examples using the three-square criterion."""
    assert n >= 0
    if not n:
        return [0]*4
    scale = 1
    while n % 4 == 0:
        scale *= 2
        n //= 4
    d = int(n % 8 == 7)
    for a in range(isqrt(n-d*d), -1, -1):
        rest = n-d*d-a*a
        for b in range(isqrt(rest), -1, -1):
            c = isqrt(rest-b*b)
            if c*c+b*b == rest:
                ans = [scale*j for j in (a, b, c, d)]
                assert sq(ans) == scale*scale*n
                return ans
    raise AssertionError(n)


# The signed system p_1^2 + p_2 = 0, p_1 p_2 - p_3 = 0.
D = 3
KDIM = 2*D+9
M = 10**5*(1+KDIM+2)


def reports(W):
    k = KDIM
    return [W[k+1]+W[2*k], W[k+2]-W[3*k]]


def value(x, Y, w, r, H, U, n):
    k = KDIM
    v, W = x+Y, w[k:]
    trace = sum(Y[::k+1])
    G = (cubic(x, Y, w, r, H, U) + (W[0]-trace)**2
         + sq(reports(W)) + (W[k]-n*W[0])**2)
    col = Y[::k]
    F = M*M*G + sq(col[1:D+5]) + sq(r) - x[0]
    if sq(v) and M*M*G <= 4*sq(v):
        T = Fraction(2*dot(v, w), sq(v))
        assert sq(v) <= 4*T*T <= 16*sq(v)
        assert sq([2*a-T*b for a, b in zip(w, v)])*sq(v) <= 4*G
        assert sq([T*Y[i*k+j]-x[i]*x[j] for i in range(k)
                   for j in range(k)]) <= 16*G
        assert (T-x[0]**2)**2 <= 16*G
        assert col[0] == 1 and col[1] == n and reports(Y) == [0, 0]
    if x[0] >= 1 and F <= x[0]:
        assert all(Y[i*k+j] == col[i]*col[j]
                   for i in range(D+1) for j in range(D+1))
        assert col[1] == n and col[2] == -n*n and col[3] == -n**3
    return F


def data(n):
    return [n, -n*n, -n**3]


def lift(n, K, q, s, perturb=False):
    p = data(n)
    h = [1]+p+q+s
    assert len(h) == KDIM and sq(h) == 2*K*K
    x = [2*K*a for a in h]
    Y = [a*b for a in h for b in h]
    v = x + Y
    w = [2*K*K*a for a in v]
    H, U = sq(v+w), dot(v, w)
    r = [0]*4
    target = sq(p)+sq(q)-2*K
    assert value(x, Y, w, r, H, U, n) == target
    if perturb:
        assert value(x, Y, w, r, H, U, n+1) == target+(2*M*K*K)**2
        assert value(x, Y, w, r, H+1, U, n) == target+M*M*(1+sq(v))
        assert value(x, Y, w, r, H, U-1, n) == target+M*M
    return [x[0], sq(v), sq(w), U, H, target]


def targets():
    count = 0
    for n in (0, 1, 2, 5, 9):
        for m in (-20261227, -18, -1, 0, 1, 42, 2026, 20261227):
            K = abs(m)+sq(data(n))+10
            q = four(m+2*K-sq(data(n)))
            s = four(2*K*K-1-m-2*K)+[0]*D
            assert lift(n, K, q, s, True)[-1] == m
            count += 1
    for m in range(256):
        k = KDIM
        assert value([0]*k, [0]*(k*k), [0]*(k+k*k), four(m), m, 0, 17) == m
    return count


def degree(values):
    d = -1
    while any(values):
        d += 1
        values = [b-a for a, b in zip(values, values[1:])]
    return d


def paths():
    for n in (0, 2, 19):
        p = data(n)
        rows = []
        for t in [*range(20), 10**15+7]:
            K = 1+sq(p)+t*t
            s = [t]+p+[t, K, K-1]
            result = lift(n, K, [0]*4, s, True)
            assert result[-1] == -2-sq(p)-2*t*t
            if t < 20:
                rows.append(result)
            else:
                # A one-unit error in U still passes the low-value test.
                assert result[-1]+M*M < 0
        degrees = [degree(column) for column in zip(*rows)]
        assert degrees == [2, 8, 16, 12, 16, 2]
    return degrees


if __name__ == "__main__":
    print("perturbed cubic identities", noisy(1800))
    print("signed targets", targets(), "nonnegative origin lifts", 256)
    print("degrees of x0, |v|^2, |w|^2, U, H, value", paths())
