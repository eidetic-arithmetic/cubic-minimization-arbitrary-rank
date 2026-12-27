"""Exact checks of two-guard.md, including expansion of the digit reports."""
from collections import defaultdict
from itertools import product
from math import isqrt, prod
from random import Random

rng = Random(164927)


def norm(seq):
    return sum(t*t for t in seq)


def unit(d, i):
    return tuple(int(i == j) for j in range(d))


def exps(d, D):
    return [a for a in product(range(D+1), repeat=d) if 0 < sum(a) <= D]


def quotient(alpha):
    return ("q", alpha)


def monomial(a, alpha):
    return prod(z**k for z, k in zip(a, alpha, strict=True))


def code(a, xi, J, alphas):
    M = xi**(2*J)+sum(xi**(2*i)*z for i, z in enumerate(a))
    values = {(0,)*len(a): 1}
    for alpha in alphas:
        i = max(j for j, k in enumerate(alpha) if k)
        tail = sum(z*xi**(2*j) for j, z in enumerate(a[i:]))
        v = monomial(a, alpha)
        difference = monomial(a[:i], alpha[:i])*tail**alpha[i]-v
        assert difference % xi**2 == 0
        values[alpha] = v
        values[quotient(alpha)] = difference//xi**2
    return M, values


def reports(d, J, alphas):
    """Expand (4), (5) symbolically in xi, M and the moment labels."""
    zero = (0,)*d
    code_row = {(0, 1, zero): 1, (2*J, 0, zero): -1}
    for i in range(d):
        code_row[2*i, 0, unit(d, i)] = -1
    yield code_row
    for alpha in alphas:
        i = max(j for j, k in enumerate(alpha) if k)
        k = alpha[i]
        prior = alpha[:i]+(0,)*(d-i)
        row = {(0, 0, prior): 1}
        for _ in range(k):
            new = defaultdict(int)
            for (s, t, beta), c in row.items():
                new[s, t+1, beta] += c
                new[s+2*J, t, beta] -= c
                for j in range(i):
                    gamma = list(beta)
                    gamma[j] += 1
                    new[s+2*j, t, tuple(gamma)] -= c
            row = new
        assert all(sum(beta) <= sum(alpha) and not any(beta[i:])
                   for _, _, beta in row)
        row[2*i*k, 0, alpha] -= 1
        row[2*i*k+2, 0, quotient(alpha)] -= 1
        yield row


def decode():
    checks = 0
    for d, D in ((1, 3), (2, 4), (3, 3), (4, 3)):
        J = 2*d*D+2
        alphas = exps(d, D)
        rows = list(reports(d, J, alphas))
        for a in product(range(-2, 3), repeat=d):
            xi = rng.choice((-257, 251))
            M, v = code(a, xi, J, alphas)
            assert all(4*abs(v[alpha]) < abs(xi) for alpha in alphas)
            for row in rows:
                assert sum(c*xi**i*M**j*v[b] for (i, j, b), c in row.items()) == 0
                checks += 1
    return checks


def budget_pairs():
    """Check every small product allowed in the induction, for both signs."""
    checks = 0
    for xi in range(-80, 81):
        if xi == 0:
            continue
        bound = (abs(xi)-1)//4
        for a, b in product(range(-bound, bound+1), repeat=2):
            p = a*b
            first = (-bound-p+xi*xi-1)//(xi*xi)
            last = (bound-p)//(xi*xi)
            assert first > last or first == last == 0
            checks += 1
    return checks


def ratio():
    count = 0
    for M in (1, 2, 5, 64, 4096, 10**15, 2**215-1):
        m = M*M+1
        cap = isqrt(25*M**3)//64
        limit = isqrt(2*M)
        assert cap*(1+limit) < m
        assert 64*cap**2 < M**3
        for _ in range(1000):
            e = rng.randint(-cap, cap)
            x = rng.randint(-limit, limit)
            assert min(abs(m-e*x), abs(-m-e*x)) > cap
            count += 1
    return count


def table():
    # Encode the example a_1=a_2^2 with D=2. Build every slot, column
    # and report in the rectangle, then perturb entries and change n.
    d, D = 2, 2
    J = 2*d*D+2
    zero = (0, 0)
    alphas = exps(d, D)
    rows = list(reports(d, J, alphas))
    rows.append({(1, 0, (1, 0)): 1, (1, 0, (0, 2)): -1})
    I = max(3*J+1, J+max(i for row in rows for i, _, _ in row))
    K = max(j for row in rows for _, j, _ in row)
    totals = [0, 0, 0]
    for a, xi in (((0, 0), 0), ((0, 0), 101), ((1, -1), -1024),
                  ((4, 2), 4096), ((9, -3), 65537)):
        if xi:
            M, v = code(a, xi, J, alphas)
        else:
            M = 0
            v = {zero: 1, **{key: 0 for alpha in alphas for key in (alpha, quotient(alpha))}}
        X = (M*M+1)*xi
        s = M*M+X*X
        w = {(i, j, z): xi**i*M**j*b for i in range(I+1)
             for j in range(K+1) for z, b in v.items()}
        edges = [((i, j, z), (i+1, j, z), ("p", i, j, z)) for i, j, z in w if i < I]
        for _, dest, p in edges:
            w[p] = M*w[dest]
        z1 = {k: X*b for k, b in w.items()}
        z2 = {k: M*b for k, b in w.items()}

        def error(t, n):
            a1 = norm(w.values())
            raw = (t*a1-2*sum((X*z1[k]+M*z2[k])*b for k, b in w.items())
                   +norm(z1.values())+norm(z2.values()))
            true = ((t-s)*a1+norm(z1[k]-X*b for k, b in w.items())
                    +norm(z2[k]-M*b for k, b in w.items()))
            assert raw == true
            E = raw+norm(w[p]-z2[dest] for _, dest, p in edges)
            E += norm(z2[p]+w[dest]-z1[src] for src, dest, p in edges)
            E += norm(w[i, j+1, z]-z2[i, j, z] for i in (0, J)
                      for j in range(K) for z in v)
            E += norm(sum(c*w[i+skip, j, z] for (i, j, z), c in row.items())
                      for skip in (0, J) for row in rows)
            E += (w[J, 0, (1, 0)]-n*w[J, 0, zero])**2
            return E

        N = (w[1, 0, zero]**2+4*(M-w[2*J, 0, zero])**2
             +sum(v[b]**2+v[quotient(b)]**2+256*w[J-1, 0, b]**2 for b in alphas))
        assert error(s, a[0]) == 0
        assert (N < M) if xi else (N == M == 0)
        assert error(s, a[0]+1) == xi**(2*J)
        assert error(s+1, a[0]) == norm(w.values())
        if xi:
            assert 128**2*error(s, a[0]+1)+N-M > M
        # An unused terminal table error need not vanish at a low value.
        z1[I, K, zero] += 1
        assert error(s, a[0]) == 1
        if xi:
            assert 128**2+N < M
        totals[0] += len(w)
        totals[1] += len(edges)
        totals[2] += 1
    return tuple(totals)


if __name__ == "__main__":
    print("expanded digit reports", decode())
    print("bounded products", budget_pairs())
    print("ratio steps", ratio())
    print("slots, first-index steps, full tables", table())
