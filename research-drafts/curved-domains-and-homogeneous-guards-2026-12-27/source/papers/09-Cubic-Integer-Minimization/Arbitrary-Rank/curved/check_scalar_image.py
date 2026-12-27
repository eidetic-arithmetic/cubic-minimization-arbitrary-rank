"""Regression checks for scalar-image.md, using arbitrary precision integers."""

from math import isqrt

from check_one_free_hard import cubic, dot, four, sq


# The test circuit has p = (n, n**2, 1), with the first entry free.
D = 3
K = 2 * D + 3
B = K - 2
C = D + 2
M = 10**6 * (1 + K + C) + 1


def report(Y):
    h = Y[::K]
    return ([Y[K + 1] - h[2], h[3] - h[0]]
            + [h[i] - h[i + D] for i in range(1, D + 1)]
            + [h[B] - h[0] - sum(Y[(K + 1) * i] for i in range(1, D + 1)),
               h[B + 1] - h[B] + h[0]])


def value(v, w, r, s, slack=0):
    x, Y = v[:K], v[K:]
    W = w[K:]
    r2 = sq(v)
    H, U = r2 + sq(w) + sq(r) + slack, dot(v, w) + s
    G = (cubic(x, Y, w, r, H, U)
         + (W[0] - sum(Y[::K+1]))**2 + sq(report(W))
         + (x[0] - 2 * Y[K*B])**2)
    h = Y[::K]
    p = h[1:D+1]
    P = 1 + sq(p)
    F = M*M*G + sq(r) - p[0]
    if r2 and M*M*G <= P:
        assert h == [1] + p + p + [P, P-1]
        assert p[0]**2 == p[1] and p[2] == 1
        assert x == [2*P*i for i in h]
        assert Y == [i*j for i in h for j in h]
        assert W[0] == 2*P*P and W[B*K] == P*W[0]
        assert w == [2*P*P*i for i in v] and G == s*s
        assert not any(r) and not slack
    return F, G, P


def lift(n):
    p = [n, n*n, 1]
    P = 1 + sq(p)
    h = [1] + p + p + [P, P-1]
    assert sq(h) == 2*P*P
    v = [2*P*i for i in h] + [i*j for i in h for j in h]
    return v, [2*P*P*i for i in v]


def decode(q):
    """Return the unique possible input and |s| for target -q."""
    assert q > 0
    j, a = 0, 2
    while q > a*a:
        j, a = j+1, a*a
    s = isqrt(a*a-q) // M
    if a*a-M*M*s*s == q:
        return j, s
    return None


def tests():
    zero = [0] * (K + K*K)
    r = [0]*4
    assert value(zero, zero, r, 0)[0] == 0
    for m in range(501):
        assert value(zero, zero, four(m), 0)[0] == m
    targets = perturbed = shifted = 0
    for j in range(11):
        a = 2**(2**j)
        n = a*a
        assert decode(n) == (j, 0)
        assert decode(2*a-2) is None
        v, w = lift(n)
        for s in sorted({0, 1, j, (a-1)//M, a//M+1, a, -a//M}):
            F, G, P = value(v, w, r, s)
            assert F == M*M*s*s-n and G == s*s and abs(F) >= a
            if F < 0:
                assert decode(-F) == (j, abs(s))
                targets += 1
            shifted += 1
        if j in (0, 4, 6, 8):
            for i in range(len(v)):
                for slot in (v, w):
                    for sign in (-1, 1):
                        slot[i] += sign
                        F, G, P = value(v, w, r, 0)
                        assert F > 0 and M*M*G > P
                        slot[i] -= sign
                        perturbed += 1
            assert value(v, w, [0, 0, 0, 1], 0)[0] == M*M*sq(v)+1-n
            assert value(v, w, r, 0, 1)[0] == M*M*(1+sq(v))-n
            # Simultaneously shift the multiplier at *every* component.
            for sign in (-1, 1):
                wrong = [b+sign*c for b, c in zip(w, v)]
                F, G, P = value(v, wrong, r, 0)
                assert F > 0 and M*M*G > P
                perturbed += 1
    print("origin lifts", 501, "table perturbations", perturbed)
    print("signed square shifts", shifted, "negative decodings", targets)
    print("largest input bits", n.bit_length(), "height bits", sq(v+w).bit_length())


if __name__ == "__main__":
    tests()
