"""Check both cubic objectives, determinant and inverse-row bound. Requires SymPy."""
from itertools import product
from random import Random
from sympy import Matrix

rng = Random(164927)


def norm(seq):
    return sum(z*z for z in seq)


def outer(x, w):
    return [[xi*wj for wj in w] for xi in x]


def data(x, t, w, Z, L):
    s = norm(x)
    R = (t*norm(w) - 2*sum(a*b*z for a, row in zip(x, Z, strict=True)
                            for b, z in zip(w, row, strict=True))
         + sum(map(norm, Z)) + norm(L))
    assert R == ((t-s)*norm(w) + norm(L)
                 + norm(z-a*b for a, row in zip(x, Z, strict=True)
                        for b, z in zip(w, row, strict=True)))
    return R


def small():
    # P=x^2-n. All variables but the input belong to {-1,0,1}.
    count = 0
    for n in (-1, 0, 1, 2):
        minimizers = []
        best = 10
        for x, *rest in product(range(-1, 2), repeat=7):
            w, Z = rest[:3], rest[3:]
            for t in range(x*x, 3):
                L = (w[1]-Z[0], w[2]-Z[1], w[1]-x, t-Z[1], w[2]-n*w[0])
                J = (w[0]-1)**2+2*data([x], t, w, [Z], L)
                count += 1
                if J < best:
                    best = J
                    minimizers.clear()
                if J == best:
                    minimizers.append((x, t, *rest))
        roots = [x for x in (-1, 0, 1) if x*x == n]
        expected = [(x, x*x, 1, x, x*x, x, x*x, x**3) for x in roots]
        assert best == int(not roots) and minimizers == (expected or [(0,)*8])
    return count


def pencil(x, n):
    # P=x_1^2-n or x_1^2*x_2-n, all the divisors of the top monomial.
    m = len(x)
    exps = list(product(range(3), *([range(2)] if m == 2 else [])))
    D = m+1
    K, B = 2*D+2*m+3, 3+n*n
    a = norm(x)+B
    mon = lambda nu: x[0]**nu[0]*(x[1]**nu[1] if m == 2 else 1)
    P = mon(exps[-1])-n
    true = [a**j for j in range(D+1)]
    true.extend(x[i]*a**j for j in range(D) for i in range(m))
    slots = {exps[0]: D}
    for nu in exps[1:]:
        slots[nu] = len(true)
        true.append(a**D*mon(nu))
    N = len(true)

    def reports(w, Z):
        L = []
        for j in range(D):
            idx = j*m+D+1
            L.extend(w[idx+i]-Z[i][j] for i in range(m))
            L.append(w[j+1]-B*w[j]-sum(Z[i][idx+i] for i in range(m)))
        for nu in exps[1:]:
            pred = list(nu)
            i = next(i for i, v in enumerate(nu) if v)
            pred[i] -= 1
            L.append(w[slots[nu]]-Z[i][slots[tuple(pred)]])
        return L + [w[-1]-n*w[D]]

    cols = [[int(i == j) for j in range(N)] for i in range(N)]
    M = Matrix([reports(w, outer(x, w)) for w in cols]).T
    assert M.shape == (N, N)
    assert abs(M.det(method="domain-ge")) == abs(P)*a**D
    if P:
        assert norm(M.inv(method="DM").row(0)) <= K*K
    else:
        assert M*Matrix(true) == Matrix.zeros(N, 1) and true[0] == 1

    s = norm(x)
    for q in (1, -2, 10**12):
        w = [u*q for u in true]
        Z = outer(x, w)
        R = data(x, s, w, Z, reports(w, Z))
        assert R == (P*q*a**D)**2
        if P == 0:
            assert s*s+s+(K*K+1)*R-w[0]**2 == s*s+s-q*q
        for _ in range(6):
            w2 = [v+rng.randrange(-5, 6) for v in w]
            Z2 = [[v+rng.randrange(-5, 6) for v in row] for row in Z]
            t = s+rng.randrange(4)
            R = data(x, t, w2, Z2, reports(w2, Z2))
            if P:
                assert w2[0]**2 <= K*K*R
    return int(P == 0)


if __name__ == "__main__":
    count = small()
    signed = (-10**8, -2, 0, 3, 5)
    roots, total = 0, 0
    for arity in (1, 2):
        for pt in product(signed, repeat=arity):
            for offset in (0, -1, 7):
                roots += pencil(pt, pt[0]**2*pt[-1]**(arity-1)+offset)
                total += 1
    print(count, "small points,", total, "determinants,", total-roots,
          "inverse rows,", roots, "singular rays")
