"""Finite checks of the integer identities behind scaling and the modular readout."""
from itertools import product
from random import Random


def unit_step(v):
    a, *r = v
    if len(r) % 2:
        r.append(0)
    w = [a*a, sum(c*c for c in r)]
    for s, t in zip(r[::2], r[1::2]):
        w += [a*(s-t), a*(s+t)]
    return w


def dot(v, w):
    return sum(a*b for a, b in zip(v, w, strict=True))


def check_sphere():
    # Work over Z, in particular without division by a possibly zero scale.
    v = [1]*4
    M = 2
    for _ in range(17):
        assert v[0] == 1 and dot(v, v) == M*M
        v = unit_step(v)
        M = M*M
    rng = Random(4217)
    for _ in range(3000):
        t = rng.randrange(1, 201)
        v = [rng.randint(-t, t) for _ in range(rng.randrange(2, 32))]
        u = unit_step(v)
        w = [rng.randint(-t, t) for _ in u]
        assert dot(u, u) == dot(v, v)**2
        p = t*dot(w, w) - 2*dot(w, u) + 2*t*dot(v, v) - t**3
        r = [t*b - c for b, c in zip(w, u)]
        assert t*p == dot(r, r) - (dot(v, v) - t*t)**2


ONE = (1, 0, 0)
ROOT = (0, 1, 0)


def mul(x, y, m):
    # theta^3 = theta + 1, theta^4 = theta^2 + theta.
    a, b, c = x
    d, e, f = y
    g = b*f+c*e
    h = c*f
    return ((a*d+g) % m, (a*e+b*d+g+h) % m, (a*f+b*e+c*d+h) % m)


def power(x, k, m):
    a = ONE
    while k:
        if k & 1:
            a = mul(a, x, m)
        x = mul(x, x, m)
        k >>= 1
    return a


def add(*terms):
    return tuple(sum(s*v[i] for s, v in terms) for i in range(3))


def lift_function(M):
    H = 4*M
    m = H**3
    e = power(ROOT, 14*(H//4), m)
    assert all((c-w) % H == 0 for c, w in zip(e, ONE))
    h = tuple((c-w)//H for c, w in zip(e, ONE))
    assert tuple(c % 2 for c in h) == (0, 0, 1)
    h2 = mul(h, h, m)
    def lift(z):
        k = 0
        for i in range((H*H).bit_length()-1):
            v = h[2]*k + H*h2[2]*(k*(k-1)//2)
            if (v-z) & (1 << i):
                k += 1 << i
        u = power(e, k, m)
        assert u[2] == (H*z) % m
        return u
    return lift


def check_powers():
    for M in [2, 4, 8, 16, 32]:
        H = 4*M
        m = H**3
        e = power(ROOT, 14*(H//4), m)
        u = ONE
        image = {}
        for k in range(H*H):
            assert u[2] % H == 0
            assert u[2] not in image
            image[u[2]] = u
            u = mul(u, e, m)
        assert u == ONE
        lift = lift_function(M)
        assert all(lift(i) == image[H*i] for i in range(H*H))


def check_gates():
    cases = 0
    rng = Random(4218)
    for M in [2, 4, 8, 16, 32, 256, 1 << 64, 1 << 256]:
        lift = lift_function(M)
        modulus = 16*M**3
        if M <= 32:
            u = {i: lift(i) for i in range(2*M+1)}
            get = u.__getitem__
            tuples = product(range(M), repeat=3)
        else:
            get = lift
            trial = []
            for _ in range(60):
                a = rng.randrange(-5*M*M, 5*M*M)
                b = rng.randrange(-3*M*M, 3*M*M)
                c = a*b + M*rng.randrange(-M, M)
                trial.extend([(a, b, c), (a, b, c+M//2)])
            tuples = trial
        for a, b, c in tuples:
            d = add((1, get(a+b)), (-1, get(a)), (-1, get(b)),
                    (-1, get(c+1)), (1, get(c)), (1, get(1)))
            assert all(q % modulus == 0 for q in d) == ((a*b-c) % M == 0)
            cases += 1
    return cases


if __name__ == "__main__":
    check_sphere()
    check_powers()
    print("Dyadic scaling and unit residues passed,", check_gates(), "product cases")
