"""Exact finite checks of the arguments in windows.md and layers.md.

Run with leancap-run python3 -B check_windows.py. Standard library only.
"""

from itertools import product
from random import Random

rng = Random(991471)


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def mv(A, v):
    return [dot(row, v) for row in A]


def pair(x, A, y):
    return dot(x, mv(A, y))


def minor(A, i, j):
    return [r[:j] + r[j+1:] for r in A[:i] + A[i+1:]]


def det(A):
    if not A:
        return 1
    return sum((-1)**j * a * det(minor(A, 0, j)) for j, a in enumerate(A[0]) if a)


def adj(A):
    return [[(-1)**(i+j)*det(minor(A, j, i)) for j in range(len(A))]
            for i in range(len(A))]


def symmetric(n):
    M = [[rng.randrange(-3, 4) for _ in range(n)] for _ in range(n)]
    return [[M[min(i, j)][max(i, j)] for i in range(n)] for j in range(n)]


def weight(M, w):
    return [[a*w for a in row] for row in M]


def add(A, B):
    return [[x+y for x, y in zip(a, b, strict=True)] for a, b in zip(A, B, strict=True)]


def solve_box(Q, ell, ranges):
    return min(product(*ranges), key=lambda x: pair(x, Q, x) + 2*dot(x, ell))


def test_digit_groups():
    checked = high = low = 0
    for _ in range(180):
        widths = [rng.randrange(1, 4) for _ in range(3)]
        positions = [0, widths[0], widths[0]+widths[1]]
        radices = [2**w for w in widths]
        s = sum(widths)
        # Three separated powers, including an empty self block at the top.
        layers = {k: symmetric(3) for k in (0, 1, 4)}
        for i in range(3):
            for k in (0, 1, 4):
                layers[k][i][i] = 0
            k = rng.choice([0, 1, 4])
            layers[k][i][i] = rng.choice([-1, 1, 1, 2])
        Q = [[sum(M[i][j] << (k*s+positions[i]+positions[j])
                  for k, M in layers.items()) for j in range(3)] for i in range(3)]
        goal = [rng.randrange(R) for R in radices]
        ell = [-v+rng.randrange(-4, 5) for v in mv(Q, goal)]
        x = solve_box(Q, ell, [range(R) for R in radices])
        for i, B in enumerate(radices):
            if not 0 < x[i] < B-1:
                continue
            k = max(k for k, M in layers.items() if M[i][i])
            scale = 2**(k*s+2*positions[i])
            grad = dot(Q[i], x)+ell[i]
            assert 2*abs(grad) <= Q[i][i]
            # Remove each later term modulo B and check each earlier contribution.
            before = after = 0
            for j in range(3):
                for h, M in layers.items():
                    shift = (h-k)*s+positions[j]-positions[i]
                    term = (M[i][j]*x[j]) << (h*s+positions[i]+positions[j])
                    if shift > 0:
                        assert term % (scale*B) == 0
                        after += term
                        high += 1
                    if shift < 0:
                        assert abs(term) <= abs(M[i][j])*scale
                        before += term
                        low += 1
            target = (-ell[i]//scale) % B
            main = layers[k][i][i]*x[i]
            error = main + after//scale - (-ell[i]//scale)
            assert abs(error) <= 9*3+4
            assert (main-target-error) % B == 0
            assert main*scale+before+after+ell[i] == grad
            checked += 1
    assert min(checked, low, high) > 0
    return checked, low, high


def test_layer_radicals():
    checked = 0
    for _ in range(180):
        T = rng.choice([4, 8, 16])
        # Rank-one leading layer. Its off-kernel cross terms need not vanish.
        a = rng.choice([-2, -1, 1, 2])
        v = [1, a]
        u = [-a, 1]
        top = [[r*c for c in v] for r in v]
        bottom = symmetric(2)
        if pair(u, bottom, u) <= 0:
            continue
        Q = add(weight(top, T**3), bottom)
        goal = [rng.randrange(T), rng.randrange(T)]
        ell = [-v+rng.randrange(-1, 2) for v in mv(Q, goal)]
        z = solve_box(Q, ell, [range(T)]*2)
        if any(not 0 <= z[i]+sign*u[i] < T for i in range(2) for sign in (-1, 1)):
            continue
        # Use e_1 at the first layer, so both signs are feasible whenever u is.
        high = ([1, 0], top, T**3)
        rows = []
        for w, A, scale in [high, (u, bottom, 1)]:
            c = dot(w, ell)
            grad = pair(w, Q, z)+c
            assert 2*abs(grad) <= pair(w, Q, w)
            row = mv(A, w)
            actual = dot(row, z)
            q, r = divmod(-c//scale, T)
            off = actual-r-T*q
            assert abs(off) <= 100
            assert (actual-r-off) % T == 0
            rows.append(row)
        assert det(rows) == pair(u, bottom, u)
        checked += 1
    assert checked > 0
    return checked


def kkt(H, B):
    n, m = len(H), len(B)
    return [H[i]+[row[i] for row in B] for i in range(n)] + [row+[0]*m for row in B]


def test_determinants():
    general = dense = 0
    for n in range(1, 5):
        for m in range(n+1):
            for _ in range(35):
                B = [[rng.randrange(-2, 3) for i in range(n)] for j in range(m)]
                H = symmetric(n)
                g = det([r[:m] for r in B])
                if not g:
                    continue
                Zt = []
                for j in range(m, n):
                    col = mv(adj([r[:m] for r in B]), [-r[j] for r in B])
                    Zt.append(col+[g*int(i == j) for i in range(m, n)])
                assert all(mv(B, z) == [0]*m for z in Zt)
                D = det(B+[mv(H, z) for z in Zt])
                if m == n:
                    assert D == g
                else:
                    assert D == (-1)**m*g**(n-m-1)*det(kkt(H, B))
                general += 1
                # Scale only the x columns, allowing arbitrary dense cross blocks.
                r = rng.randrange(n+1)
                H0 = [[H[i][j] if (i < r) != (j < r) else 0 for j in range(n)]
                      for i in range(n)]
                if not det(kkt(H0, B)):
                    continue
                for U in [2, 8, 32]:
                    B1 = [[a*(U if j < r else 1) for j, a in enumerate(row)] for row in B]
                    assert det(kkt(H0, B1))*U**(n-m) == det(kkt(H0, B))*U**(2*r)
                    dense += 1
    assert min(general, dense) > 0
    return general, dense


def test_windows():
    checked = 0
    # Three two-coordinate windows. Force the middle-window sum as an equation.
    for _ in range(140):
        lo, W, hi = [2**rng.randrange(2, 7) for j in range(3)]
        H = symmetric(2)
        u = [1, -1]
        if pair(u, H, u) <= 0:
            continue
        c = rng.randrange(1, 2*W-2)
        before = [rng.randrange(lo) for i in range(2)]
        after = [rng.randrange(hi) for i in range(2)]
        def full(z):
            return [before[i]+lo*z[i]+lo*W*after[i] for i in range(2)]
        allowed = [(z, c-z) for z in range(W) if 0 <= c-z < W]
        ell = [-v+rng.randrange(-lo, lo+1) for v in mv(H, full(rng.choice(allowed)))]
        z = min(allowed, key=lambda z: pair(full(z), H, full(z))+2*dot(ell, full(z)))
        if min(z) == 0 or max(z) == W-1:
            continue
        target = (-dot(u, ell)//lo) % W
        error = pair(u, H, z)+W*pair(u, H, after)-(-dot(u, ell)//lo)
        assert abs(error) <= 19
        q, r = divmod(pair(u, H, z)-target-error, W)
        assert r == 0 and abs(q) <= 32
        L = [[1, 1], mv(H, u)]
        D = det(L)
        assert D != 0
        incoming = mv(adj(L), [c, target+error])
        outgoing = mv(adj(L), [0, q])
        for i in range(2):
            assert D*z[i] == incoming[i]+W*outgoing[i]
            assert (incoming[i]+(W % abs(D))*outgoing[i]) % D == 0
        # Replacing W by its residue is correct only in the divisibility row.
        checked += 1
    assert checked > 0
    return checked


def test_growing_remainders():
    checked = 0
    for K in (2, 4, 8, 16):
        U = 2**K
        S, T = U**K, U**(K*K)
        D = S-2
        assert T % D == U
        for _ in range(80):
            A, B, F = symmetric(2), symmetric(2), symmetric(2)
            x0, y0 = [[rng.randrange(4) for i in range(2)] for j in range(2)]
            b = [v+T*w+rng.randrange(-2, 3)*D for v, w in zip(mv(A, y0), mv(B, x0))]
            first, second = [], []
            for x1, x2, y1, y2 in product(range(4), repeat=4):
                x, y = [x1, x2], [y1, y2]
                a, p = mv(A, y), mv(B, x)
                if all((v+T*w-c) % D == 0 for v, w, c in zip(a, p, b)):
                    first.append((pair(x, F, y), x, y))
                qr = [divmod(c % D-v-U*w, D) for v, w, c in zip(a, p, b)]
                if all(r == 0 and abs(q) <= 50*U for q, r in qr):
                    second.append((pair(x, F, y), x, y))
            assert first and first == second
            checked += 1
    return checked


if __name__ == "__main__":
    print("Digit derivatives, earlier and later terms", test_digit_groups())
    print("Two-layer constrained minima", test_layer_radicals())
    print("Stationarity determinants and dense scalings", test_determinants())
    print("Three-window eliminations", test_windows())
    print("Growing-remainder systems", test_growing_remainders())
