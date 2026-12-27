"""Exact checks for small-certificates.md. Requires SymPy."""
from itertools import product
from random import Random

from sympy import Matrix, Poly, Symbol, diag, eye, zeros


def basis_trial(degrees, rng):
    """Recover both filtrations from a weighted polynomial square decomposition."""
    j = Symbol("j")
    n = len(degrees)
    # Inject a long inverse, a changing kernel and mixed initial coordinates.
    h = eye(n)
    for i in range(n - 1):
        if degrees[i] == 0:
            h[i, i+1] = -j
    u = eye(n)
    for _ in range(n*2):
        i, k = rng.sample(range(n), 2)
        u[i, :] += rng.choice((-2, -1, 1, 2))*u[k, :]
    h = h*u
    a, b = h.subs(j, 0), h.diff(j)
    gram = h.T*diag(*(j**d if d >= 0 else 0 for d in degrees))*h
    assert all(Poly(p, j).degree() <= 2 for p in gram)
    basis = []
    evaluations = []
    weights = []
    for bound, e in [(-1, e) for e in range(n+1)] + [(t, n) for t in range(3)]:
        # For h(v)<=bound set all prohibited coefficients in h*v to zero.
        entries = []
        for i, d in enumerate(degrees):
            if d < 0:
                continue
            for r in range(max(0, (bound-d)//2+1), e+2):
                row = []
                for k in range(e+1):
                    row += list((a if k == r else b if k == r-1
                                 else zeros(n, n)).row(i))
                entries.append(row)
        for col in Matrix(len(entries), (e+1)*n, sum(entries, [])).nullspace():
            ev = col[:n, :]
            if Matrix.hstack(*evaluations, ev).rank() == len(evaluations):
                continue
            v = sum((j**k*col[k*n:(k+1)*n, :] for k in range(e+1)), zeros(n, 1))
            evaluations.append(ev)
            basis.append(v)
            weights.append(bound)
    assert sorted(degrees) == weights
    V = Matrix.hstack(*basis)
    assert Poly(V.det(), j).degree() == 0
    G = (V.T*gram*V).applyfunc(lambda p: p.expand())
    idx = [i for i, d in enumerate(weights) if d >= 0]
    limit = zeros(n-len(idx), n)  # check the kernel block exactly
    assert G[:n-len(idx), :] == limit
    out = zeros(len(idx), len(idx))
    for i, r in enumerate(idx):
        for k, s in enumerate(idx):
            t = weights[r] + weights[s]
            p = Poly(G[r, s], j)
            assert p.degree() <= t//2
            if not t % 2:
                out[i, k] = p.nth(t//2)
    assert out.is_positive_definite
    return max(Poly(v, j).degree() for v in V)


def bases():
    rng = Random(25321)
    lengths = []
    for n in range(3, 8):
        for last in (-1, 2):
            lengths.append(basis_trial([0]*(n-1)+[last], rng))
        lengths.append(basis_trial([0]*(n-3)+[1, 2, -1], rng))
    assert max(lengths) == 6
    return len(lengths), max(lengths)


def chain():
    checked = 0
    for x in range(-4, 6):
        for extra in range(5):
            t = x*x+extra
            for a in product(range(-2, 3), repeat=4):
                pairs = list(zip((1,)+a, a))
                left = sum(v*v-2*x*v*w+t*w*w for w, v in pairs)
                right = sum((v-x*w)**2+extra*w*w for w, v in pairs)
                assert left == right
                assert (left == 0) == (not extra and a == tuple(x**i for i in range(1, 5)))
                checked += 1
    for n in range(1, 60):
        v = [13**i for i in range(n+1)]
        assert sum(b*b-26*b*a+169*a*a for a, b in zip(v, v[1:])) == 0
    return checked


def penalties():
    checked = 0
    for h in range(1, 5):
        a = [i+2 for i in range(h)]
        for target in range(-1, sum(a)+2):
            best = 0
            binary = []
            for w in product(range(-2, 4), repeat=h):
                p = (sum(x*y for x, y in zip(w, a))-target)**2+sum(x*(x-1) for x in w)
                bits = sum(x*2**i for i, x in enumerate(w))
                f = 2**(h+2)*p-bits
                assert (1+p/(h+1) == 1) == (p == 0)
                if not p:
                    assert set(w) <= {0, 1}
                    binary.append(bits)
                else:
                    assert f > 0
                best = min(best, f)
                checked += 1
            assert best == -max(binary, default=0)
    return checked


def pell():
    a, b = 1, 0
    seen = set()
    for j in range(1, 2049):
        a, b = 3*a+4*b, 2*a+3*b
        assert a*a-2*b*b == 1
        assert (b & -b) == 2*(j & -j)
        for k in range(1, 12):
            m = 2**(k+2)
            if b % m == m//2 and (a % m in (1, m-1)) and k not in seen:
                seen.add(k)
                assert j == 2**k and a % m == 1
                X, Z = (a-1)//m, (b-m//2)//m
                assert X >= max(1, abs(Z))
                assert (m*X+1)**2-2*(m*Z+m//2)**2 == 1
    assert len(seen) == 11
    return len(seen), X.bit_length()


def lift():
    tests = 0
    for x, t, v, w in product(range(-5, 6), repeat=4):
        rho = 1+x*x+t*t+v*v+w*w
        for extra in (0, 1, 20):
            H = rho+max(0, x*x-t)+extra
            for slope in (1+v*v, (v+3*w-1)**2+v*(v-1)+w*(w-1)-1):
                C = 32
                assert slope <= C*rho
                assert (t*slope+(C+1)*H*(H-rho)
                        >= max(t, x*x)*slope+H*(H-rho))
                tests += 1
    return tests


if __name__ == "__main__":
    print("basis trials, largest recovered degree", bases())
    print("chain checks", chain())
    print("penalty checks", penalties())
    print("Pell first hits, last minimum bits", pell())
    print("two-bound lifts", lift())
