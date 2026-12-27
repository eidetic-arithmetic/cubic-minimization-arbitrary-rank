"""Exact arithmetic checks for scale-break.md. No primality oracle is needed."""
from itertools import permutations, product
from math import comb, gcd, isqrt, prod
from random import Random

rng = Random(164927)
C = 16


def norm(v):
    return sum(x * x for x in v)


def mul(a, b):
    r, x, y, z = a
    s, u, v, w = b
    return (r*s-x*u-y*v-z*w, r*u+x*s+y*w-z*v,
            r*v-x*w+y*s+z*u, r*w+x*v-y*u+z*s)


def rotate(a, v):
    pure = mul(mul(a, (0, *v)), (a[0], *(-x for x in a[1:])))
    assert pure[0] == 0 and norm(pure) == norm(a)**2 * norm(v)
    return pure[1:]


def root(a, p, e):
    x = next((u for u in range(1, p) if (u*u-a) % p == 0), None)
    if x is None:
        return None
    mod = p
    for _ in range(e-1):
        x += mod * (((a-x*x)//mod * pow(2*x, -1, p)) % p)
        mod *= p
    assert (x*x-a) % mod == 0
    return x


def local():
    # All matrices are tuples in row-major order.
    def mm(a, b):
        x, y, z, w = a
        r, s, t, u = b
        return x*r+y*t, x*s+y*u, z*r+w*t, z*s+w*u

    def adj(a):
        x, y, z, w = a
        return w, -y, -z, x

    count = 0
    for p, e in product((5, 13, 17, 29, 37), (1, 2, 3)):
        q = p**e
        j = root(-1, p, e)
        for _ in range(160):
            x, y, z = (rng.randrange(q) for _ in range(3))
            if norm((x, y, z)) % p == 0:
                continue
            target = rng.randrange(q)
            m = (j*x, y+j*z, -y+j*z, -j*x)
            for s in ((1, 0, 0, 1), (0, 1, -1, 0), (1, 1, 0, 1)):
                h = mm(mm(s, m), adj(s))[1]
                if h % p:
                    break
            assert h % p
            t = (-j*target*pow(h, -1, q)) % q
            a, b, c, d = mm((1, 0, t, 0), s)
            u = ((a+d)*pow(2, -1, q), (a-d)*pow(2*j, -1, q),
                 (b-c)*pow(2, -1, q), (b+c)*pow(2*j, -1, q))
            assert gcd(*u, q) == 1 and norm(u) % q == 0
            assert rotate(u, (x, y, z))[0] % q == target
            count += 1
    return count


def two_squares(n):
    """Try Cornacchia and accept only a directly checked pair."""
    if n < 5 or n % 4 != 1:
        return None
    for a in (2, 3, 5, 7, 11, 13):
        x = pow(a, (n-1)//4, n)
        if (x*x+1) % n:
            continue
        s, t = n, x
        while t*t > n:
            s, t = t, s % t
        r = isqrt(n-t*t)
        if r*r+t*t == n:
            return r, t
    return None


def lift(p, k, n0, target, second=False):
    """Find an actual norm q^8 quaternion in a class for our examples."""
    q = p**k
    j = root(-1, p, 2*k)
    if second:
        x0 = isqrt(p-1)
        assert x0*x0 == p-1
        if j % p != x0:
            j = -j
        W = (1, 0, 0, 0)
        for _ in range(9*k):
            W = mul(W, (x0, 0, 1, 0))
        assert norm(W) == q**9
        j = -j
    for w in range(2, 2000, 2):
        pair = two_squares(n0-w*w)
        if not pair:
            continue
        for x, y, z in permutations((*pair, w)):
            for z0 in (z, -z):
                a = 2*(x+j*z0)
                if second:
                    if y % 2 == 0:
                        continue
                    a *= -4*W[2]**2
                if a % p == 0:
                    continue
                h = root(target*pow(a, -1, q), p, k)
                if h is None:
                    continue
                # (h,0,jh,0) has the desired first component modulo q.
                for step in range(2000):
                    r = h+step*q
                    s = (j*r) % (q*q)
                    if r % 2 != s % 2:
                        s += q*q
                    assert (r*r+s*s) % (q*q) == 0
                    rs = two_squares(q**6-(r*r+s*s)//(q*q))
                    if rs:
                        u = (r, q*rs[0], s, q*rs[1])
                        assert norm(u) == q**8
                        if second:
                            u = mul(W, u)
                        b, v, t = rotate(u, (x, y, z0))
                        assert b % q == target % q
                        assert b*b+v*v+t*t == q**(34 if second else 16)*n0
                        return b, v, t
    raise AssertionError("no example found")


def digits():
    count = 0
    for d, degree in ((2, 3), (3, 2), (4, 2)):
        alphas = [a for a in product(range(degree+1), repeat=d)
                  if 0 < sum(a) <= degree]
        for a in product(range(-2, 3), repeat=d):
            L = 4*rng.randrange(8, 16)**2+1
            moments = {i: prod(x**e for x, e in zip(a, i)) for i in alphas}
            data = (1, *a, *(v for i, v in moments.items() if sum(i) > 1), 0)
            k = 2*len(data)-1
            q = L**k
            prefix, vv = 0, []
            for j, v in enumerate(data):
                prefix += v*L**(2*j)
                vv.append(L**(k-2*j-1)*prefix)
            b = prefix+q*rng.randrange(-q, q)
            assert C*C*norm(vv) < q*q
            assert (q*q-C*C*norm(vv)) % L == (-C*C) % L
            for alpha, value in moments.items():
                i = max(j+1 for j, h in enumerate(alpha) if h)
                h = alpha[i-1]
                prior = prod(a[j]**alpha[j] for j in range(i-1))
                tail = b-1-sum(a[j]*L**(2*j+2) for j in range(i-1))
                assert (prior*tail**h-L**(2*i*h)*value) % L**(2*i*h+2) == 0
                count += 1
    return count


def division(X, b, r, s, u, c, perturb):
    """Run the special table rows in (2),(9), and check the error bound."""
    m = len(u)
    k = 2*m-1
    L = 4*X*X+1
    q, H = L**k, L**(9*k)
    errors = []

    def noisy(a):
        z = rng.randint(-3, 3) if perturb else 0
        errors.append(z)
        return a+z

    def power(v, j):
        for _ in range(j):
            h = noisy(noisy(X*v))
            v = noisy(v+4*noisy(X*h))
        return v

    # A table entry followed by its storage report.
    sq = noisy(noisy(b*b))
    tail = sq+noisy(noisy(r*r))+noisy(noisy(s*s))-power(1, 18*k)
    vv = []
    for j, a in enumerate(u):
        e = 2*j+1
        vv.append(L**(k-e)*b+q*a)
        bu = noisy(noisy(b*a))
        tail += C*C*(power(sq, 18*k-2*e)+2*power(bu, 18*k-e))
    residual = 2*power(c, 18*k)-tail
    errors.append(residual)
    R = norm(errors)
    B = 1+(3*m*C*C+6)*(2+162*k)
    K = 2*(B+1)**2
    J = 1+c+C*C//2*norm(u)
    n = C*C*q**16*norm(vv)+b*b+r*r+s*s
    assert (2*H*H*J-H*H-n)**2 <= (2*B*H*H)**2*R
    assert 8*(J+K*R) >= 3
    if R:
        assert J+K*R > 1
    return R, K


def example(X, a, second=False):
    # P(a) = a^2-a. Both possible inputs have complete positive lifts.
    L = 4*X*X+1
    data = (1, a, a*a, 0)
    k = 2*len(data)-1
    q = L**k
    prefix = [sum(v*L**(2*j) for j, v in enumerate(data[:i+1]))
              for i in range(len(data))]
    vv = [v*L**(k-2*j-1) for j, v in enumerate(prefix)]
    n0 = q*q-C*C*norm(vv)
    assert n0 > 0 and n0 % 8 == 1
    b, r, s = lift(L, k, n0, prefix[-1], second)
    u = [(v-b)//L**(2*j+1) for j, v in enumerate(prefix)]
    for j, v in enumerate(prefix):
        assert b+L**(2*j+1)*u[j] == v
    for h in (1, 2):
        z, rem = divmod((b-1)**h-L**(2*h)*a**h, L**(2*h+2))
        assert rem == 0 and (b-1)**h == L**(2*h)*(a**h+L*L*z)
    c = -(C*C//2)*norm(u)
    if second:
        # The arithmetic lemma uses x^2+1. Its additional restriction
        # x=2D_*X for integral polynomial coefficients is checked below.
        H = q**18
        eta = root(-1, L, 18*k)
        if eta % L != 2*X:
            eta = -eta
        if eta % 2:
            eta += H
        v, rem = divmod(s-eta*b, 2*H)
        assert rem == 0 and r % (q**9) == 0
        c -= 2*v*v
        tail = (1+eta*eta)*b*b+r*r+4*H*eta*b*v-H*H
        for j, slot in enumerate(u):
            e = 2*j+1
            tail += C*C*(L**(36*k-2*e)*b*b+2*L**(36*k-e)*b*slot)
        assert 2*H*H*c == tail
        assert 1+c+C*C//2*norm(u)+2*v*v == 1
        return X, a, q, b.bit_length()
    R, K = division(X, b, r, s, u, c, False)
    assert R == 0
    # All further slots are evaluated exactly, so the table cancels.
    assert a*a == a
    for y in (-3, -1, 0, 1, 2):
        for n in (0, 1, 2):
            Y = tuple(y*t for t in (X, b, r, s))
            w = (y, *(y*v for v in (b, r, s, c, *u, *data)))
            t = y*norm((X, b, r, s))
            zw = norm(Y)*norm(w)*y//(y*y) if y else 0
            z2 = norm(Y)*norm(w)//(y*y) if y else 0
            raw = t*norm(w)-2*zw+y*z2
            assert raw == 0
            E = (y*a-y*n)**2
            for fixed in (False, True):
                Q = y*t-norm(Y)-(E if fixed else 0)
                F = y**3+y*y*(y*c)+C*C//2*y*norm(y*v for v in u)
                F += K*(raw+(0 if fixed else y*E))
                assert (Q >= 0 and F == 1) == (n == a and y == 1)
                assert (Q == 0 and F == 1) == (n == a and y == 1)
    return X, a, q, b.bit_length()


def polynomial_root():
    count = 0
    for k in (1, 3, 5, 7):
        D = 4**(18*k)
        for X in (-17, -2, -1, 0, 1, 3, 21):
            x = 2*D*X
            L = 1+x*x
            H = L**(18*k)
            eta = sum((x//4**j)*comb(2*j, j)*L**j for j in range(18*k))
            assert eta % 2 == 0 and (eta-x) % L == 0
            assert (eta*eta+1) % H == 0
            assert abs(X)**(72*k) <= H*H
            count += 1
    return count


def noise():
    for _ in range(250):
        X = rng.randint(-6, 6)
        M = 10**rng.randrange(1, 150)
        b, r, s, c = (rng.randint(-M, M) for _ in range(4))
        u = [rng.randint(-M, M) for _ in range(rng.randrange(2, 7))]
        division(X, b, r, s, u, c, True)
    return 250


def block(X, g, b, a0, b0, u, v, z, w, zp, wp, perturb):
    """Verify (16)-(18), including the errors in reading each product."""
    x = X*g
    L = 1+x*x
    a, c = a0-x*u, b0-x*v
    C0, D0 = -b0+2*x*v, a0-2*x*u
    N = norm((a, u, c, v))
    ez, ew = zp-x*z, wp-x*w
    fz, fw = C0-b*a0-z-x*zp, D0-b*b0-w-x*wp
    J = u*u+v*v+a0*w-b0*z+u*ew-v*ez
    assert a0*D0-b0*C0 == N-L*(u*u+v*v)
    assert N-L*J == a0*fw-b0*fz+(x*a0-L*u)*ew-(x*b0-L*v)*ez
    assert (N-L*J)**2 <= N*L*norm((ez, ew, fz, fw))
    errors = [rng.randint(-9, 9) if perturb else 0 for _ in range(8)]
    tu, tv, tz, tw, tp, tq, ta, tb = errors
    R = norm(errors)+norm((ez-g*tz, ew-g*tw, fz+2*g*tv-ta-g*tp,
                           fw-2*g*tu-tb-g*tq))
    B = 2*(2+3*g)
    assert norm((ez, ew, fz, fw)) <= B*B*R
    assert 4*J+B*B*R >= 0
    return J, R


def noisy_blocks():
    for _ in range(2400):
        P = 5
        M = 10**rng.randrange(1, 90)
        X, b, A, B, u, v, z, w, zp, wp = (rng.randint(-M, M) for _ in range(10))
        J, R = block(X, 4*P, b, P*A, P*B, 1+P*u, P*v, z, w, P*zp, P*wp, True)
        assert J % P == 1
        K = 2+(2*(2+12*P))**2
        assert 2*(1+(J-1)//P+K*R) > 1+4*R
    return 2400


def shell(p):
    pairs = {}
    for x, y in product(range(-p, p+1), repeat=2):
        pairs.setdefault(x*x+y*y, []).append((x, y))
    return [(*a, *b) for s, aa in pairs.items() for a in aa
            for b in pairs.get(p*p-s, ())]


def crt(a, m, b, n):
    u = a+m*(((b-a)*pow(m, -1, n)) % n)
    assert (u-a) % m == 0 and (u-b) % n == 0
    return u, m*n


def row_scalar(a, b, c, d, m):
    # Find a scalar taking the first row to the second modulo m.
    def bezout(x, y):
        u, v, r, s = 1, 0, 0, 1
        while y:
            q = x//y
            x, y, u, v, r, s = y, x-q*y, r, s, u-q*r, v-q*s
        return x, u, v
    g, u, v = bezout(a, b)
    k = ((u*c+v*d)*pow(g, -1, m)) % m
    assert (c-k*a) % m == (d-k*b) % m == 0
    return k


def rank_four():
    """Explicit simultaneous lifts for h_2 = h_1^2 and a shared b."""
    P = 5
    primes = (13, 17)
    gs = (20, 40)
    d = 30000
    V = 1+2*(1+max(gs))
    assert d > 4*V*V+2*V
    rotations = {p: shell(p) for p in primes}
    X, step = 0, 2*3*5
    for g, p in zip(gs, primes):
        q = p**5
        x = root(p**4-1, p, 5)*pow(g, -1, q)
        X, step = crt(X, step, x, q)
    outputs = []
    for n in (0, 1, 2, 3, 7, 13):
        for j in range(20):
            X0 = X+j*step
            M = 1+d*X0**4
            Ls = [1+(g*X0)**2 for g in gs]
            if gcd(M, prod(Ls)) != 1 or gcd(*Ls) != 1:
                continue
            slots = []
            b, mod = n, M
            for h, g, p, L in zip((n, n*n), gs, primes, Ls):
                T = p*p
                x = g*X0
                a = 4*P*p*T*(2*h+1)
                assert L % (p*T*T) == T*T
                n0 = (L-a*a)//(T*T)
                assert n0 % 8 == 1 and n0 % p == 1 and n0*T*T % P == 1
                for c0 in range(2, 350, 2):
                    pair = two_squares(n0-c0*c0)
                    if not pair:
                        continue
                    U = (*pair, c0)
                    for Z in rotations[p]:
                        u, c, v = rotate(Z, U)
                        if u % p == 0 or (u % P, c % P, v % P) != (1, 0, 0):
                            continue
                        A, B = a+x*u, c+x*v
                        if gcd(A, B, L) != 1:
                            continue
                        assert norm((a, u, c, v)) == L
                        t = row_scalar(A, B, -B+2*x*v, A-2*x*u, L)
                        b, mod = crt(b, mod, t, L)
                        slots.append((g, x, L, A, B, u, v))
                        break
                    else:
                        continue
                    break
            if len(slots) != 2:
                continue
            assert (b-n) % M == (b*n-n*n) % M == 0
            for bb in (b, b+mod, b-mod):
                for g, x, L, A, B, u, v in slots:
                    z = (-B+2*x*v-bb*A)//L
                    w = (A-2*x*u-bb*B)//L
                    zp, wp = x*z, x*w
                    assert all(q % P == 0 for q in (A, B, u-1, v, zp, wp))
                    J, R = block(X0, g, bb, A, B, u, v, z, w, zp, wp, False)
                    assert (J, R) == (1, 0)
                outputs.append((n, bb.bit_length()))
            break
        else:
            raise AssertionError("no simultaneous lift")
    return len(outputs), max(bits for _, bits in outputs)


if __name__ == "__main__":
    print("primitive quaternion classes", local())
    print("signed moment congruences", digits())
    print("perturbed division tables", noise())
    print("integral lifts (X, input, modulus, carrier bits)",
          [example(X, a) for X, a in ((2, 0), (3, 1), (5, 0), (5, 1))])
    print("even polynomial roots", polynomial_root())
    print("two-square congruence (X before rescaling, input, modulus, carrier bits)",
          [example(X, a, True) for X, a in ((2, 0), (3, 1), (5, 0), (5, 1))])
    print("perturbed determinant blocks", noisy_blocks())
    print("rank-four lifts, maximum carrier bits", rank_four())
