"""Generate and check finite Newton certificates for the section degree theorem.

All arithmetic is integral. A certificate is a list r_0,...,r_D of four-vectors
of ordinary integers. It stands for sum_j r_j binomial(y,j). The verifier uses
only this list and the modulus. The dyadic generator implements the independent
norm-factor argument of the appendix, to finite precision.
"""

from functools import lru_cache
from itertools import product
from math import comb, factorial

ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def times(s, x):
    return tuple(s*a for a in x)


def sub(x, y):
    return add(x, times(-1, y))


def residue(x, s):
    return tuple(a % s for a in x)


def norm(x):
    return sum(a*a for a in x)


def evaluate(c, y):
    # Newton evaluation also at negative arguments.
    r = ZERO
    b = 1
    for j, a in enumerate(c):
        r = add(r, times(b, a))
        b = (b*(y-j))//(j+1)
    return r


def verify(c, s):
    """A finite test that proves the congruence for all integer arguments."""
    assert s > 1 and c and all(len(a) == 4 and all(type(x) is int for x in a) for a in c)
    degree = max(1, (s & -s)//2)
    assert len(c) == degree+1 and any(x % s for x in c[-1])
    for y in range(2*degree+1):
        r = tuple(sum(comb(y, j)*col[j] for j in range(len(c))) for col in zip(*c))
        assert (norm(r)-y) % s == 0
    # Independent backward interpolation checks and replay of the Horner lift.
    # d=3, witness (2,4,1), reports a1^2=a2, a3=1 and a1=n=2.
    for y in [-s-3, -s, -1, 0, 1, s+10, 17*s+7]:
        r = evaluate(c, y)
        m, rem = divmod(norm(r)-y, s)
        assert rem == 0
        a = (2, 4, 1)
        X = 36*(norm(a)+norm(a)**2)+m
        assert s*horner(X, a)+norm(r) == y
    return 2*degree+1



def horner(X, a):
    """Evaluate the expanded cubic on the full d=3 exact lift at scale K=6."""
    b = (1,)+a
    M = X**3 + sum(t*X**j for j, t in enumerate(a))
    t = X*X+M*M
    D = list(b)+[x*y for x in a for y in a]
    v = D.copy()
    ends, edges = [], []
    for i in range(4):
        s = i
        for j in reversed(range(3)):
            digit = 3*i+j+1
            v.append(X*v[s]+D[digit])
            edges.append((len(v)-1, s, digit))
            s = len(v)-1
        ends.append(s)
    start = len(v)
    v.extend(times(X, D))
    assert len(v) == 38
    p, U = times(M, v), times(X, v)
    V, W = times(X, p), times(M, p)
    table = t*(norm(v)+norm(p))+norm(U)+norm(V)+norm(p)+norm(W)
    for i, x in enumerate(v):
        table -= 2*(x*(X*U[i]+M*p[i])+p[i]*(X*V[i]+M*W[i]))
    reports = []
    for row, lift in ((v, U), (p, V)):
        reports.extend(row[i]-row[j]-lift[s] for i, s, j in edges)
        reports.extend(row[start+i]-lift[i] for i in range(len(D)))
    for i, h in enumerate(ends):
        reports.extend((v[h]-p[i], p[start+i]-U[h]))
    reports.extend((v[start+4]-v[start+2], v[start+3]-v[start], v[start+1]-2*v[start]))
    assert table == 0 and not any(reports)
    return 36*(table+norm(D[1:])+norm(reports))-X


# Hamilton quaternions in the basis 1,omega,pi,omega*pi.
def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f-2*(c*g-c*h+d*h),
            a*f+b*e-b*f-2*(d*g-c*h),
            a*g-b*h+c*e-c*f+d*f,
            a*h+b*g-b*h+d*e-c*f)


def bar(x):
    a, b, c, d = x
    return a-b, -b, -c, -d


def twice_hamilton(x):
    a, b, c, d = x
    return 2*a-b, b+2*c, b-2*c+2*d, b-2*d


def qnorm(q):
    # A*conj(A)+2*B*conj(B) as a polynomial, low coefficient first.
    p = [0]*(2*len(q)-1)
    for i, (a, b, c, d) in enumerate(q):
        for j, (e, f, g, h) in enumerate(q):
            p[i+j] += a*e-a*f+b*f+2*(c*g-c*h+d*h)
    return p


def remaindermonic(p, c, modulus):
    d = len(c)-1
    assert c[d] == 1
    p = list(p)
    for j in range(len(p)-1, d-1, -1):
        x = p[j] % modulus
        if x:
            for i in range(d):
                p[j-d+i] -= x*c[i]
    return [a % modulus for a in p[:d]]


def valuation(x):
    assert x
    return (x & -x).bit_length()-1


def weight(p, H, e):
    # All weights in the computation are multiplied by e.
    return min((e*valuation(x)+H*i for i, x in enumerate(p) if x), default=10**12)


def central(k, c, m, H, e, l):
    """Isolate a monic norm factor by iterated correction of the remainder."""
    n = 1 << k
    V = n-1-k+m
    lead = V-l*H//e
    modulus = 1 << (V+k+2)
    p = [1]
    for i in range(n):
        p = [(x*(c-i)+y) % modulus for x, y in zip(p+[0], [0]+p, strict=True)]
    p[0] = (p[0]+c*factorial(n-1)) % modulus
    p[1] = (p[1]+factorial(n-1)) % modulus
    C = [1 << (V-lead)]+[0]*(l-1)+[1]
    if e == 1:
        C[l//2] = 1 << (l*H//2)
    previous = e*V
    while True:
        r = remaindermonic(p, C, modulus)
        w = weight(r, H, e)
        assert w > previous
        if w >= e*(V+k+1):
            return C
        previous = w
        for i, x in enumerate(r):
            assert x % (1 << lead) == 0
            C[i] += x >> lead


# F_4 = {0,1,omega,1+omega}, with XOR addition.
def fmul(x, y):
    return ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))[x][y]


def initial(C, H, e):
    l = len(C)-1
    b = l//2
    Q = [ZERO]*b+[ONE]
    if e == 1:
        u = b//2
        Q[0] = times(1 << (b*H), ONE)
        Q[u] = times(1 << (u*H), ONE)
        discrepancy = sub(C, qnorm(Q))
        assert weight(discrepancy, H, e) > l*H
        err = [(x >> (1+(l-i)*H)) & 1 for i, x in enumerate(discrepancy)]
        a = [1]+[0]*(u-1)+[1]+[0]*(u-1)+[1]
        rem = remaindermonic(err, a, 2)
        # B=1+(Z^u+omega)*(1+err mod (Z^u+omega^2)).
        for j in range(u):
            z = int(j == 0) ^ rem[j] ^ fmul(3, rem[u+j])
            for i, v in [(j+u, z), (j, int(j == 0) ^ fmul(2, z))]:
                Q[i] = add(Q[i], times(1 << ((b-i)*H), (0, 0, v & 1, v >> 1)))
    elif e == l:
        Q[0] = (0, 0, 1 << ((H-1)//2), 0)
    else:
        t = b//e
        # (Z+omega+J)^t = A+B*J.
        A, B = [1]+[0]*t, [0]*(t+1)
        for _ in range(t):
            A, B = ([fmul(2, A[i]) ^ (A[i-1] ^ B[i-1] if i else 0) for i in range(t+1)],
                    [A[i] ^ fmul(3, B[i]) ^ (B[i-1] if i else 0) for i in range(t+1)])
        assert A[-1] == 1 and B[-1] == 0
        for j in range(t):
            Q[j*e] = times(1 << ((t-j)*H), (A[j] & 1, A[j] >> 1, 0, 0))
            Q[j*e+e//2] = times(1 << ((t-j)*H-(H+1)//2), (0, 0, B[j] & 1, B[j] >> 1))
    assert weight(sub(C, qnorm(Q)), H, e) > l*H
    return Q


def solve_bits(columns, rhs):
    pivots = {}
    for i, bits in enumerate(columns):
        v = 1 << i
        while bits:
            p = bits.bit_length()-1
            if p not in pivots:
                pivots[p] = bits, v
                break
            bits ^= pivots[p][0]
            v ^= pivots[p][1]
    sol = 0
    while rhs:
        x, v = pivots[rhs.bit_length()-1]
        rhs ^= x
        sol ^= v
    return sol, len(pivots)


def normlift(C, H, e, k):
    """Solve each finite trace equation by independent binary elimination."""
    Q = initial(C, H, e)
    b = len(Q)-1
    for p in range(1, e*(k+1)):
        w = 2*b*H+p
        degrees = [i for i in range(2*b) if (w-H*i) % e == 0]

        def bits(poly):
            assert weight(poly, H, e) >= w
            return sum(((poly[i] >> ((w-H*i)//e)) & 1) << i for i in degrees)

        original = qnorm(Q)
        rhs, steps, cols = bits(sub(C, original)), [], []
        for i, j in product(range(b), range(4)):
            exponent = b*H+p-i*H
            if j >= 2:
                if e == 1 and p == 1:
                    continue
                exponent -= max(e//2, 1)
            if exponent % e:
                continue
            inc = tuple(int(j == h) << (exponent//e) for h in range(4))
            trial = Q.copy()
            trial[i] = add(trial[i], inc)
            cols.append(bits(sub(qnorm(trial), original)))
            steps.append((i, inc))
        sol, rank = solve_bits(cols, rhs)
        assert rank == (b if e == p == 1 else len(degrees))
        for j, (i, inc) in enumerate(steps):
            if sol & (1 << j):
                Q[i] = add(Q[i], inc)
        assert weight(sub(C, qnorm(Q)), H, e) > w
    return Q


def factors(k):
    """Generate every centre and the local quaternion norm factor."""
    size = 1
    for m in range(k-1):
        L = k-m
        j = L.bit_length()
        num = (1 << j)-L-1
        den = 1 << (j-1)
        g = num & -num if num else den
        e = den//g
        H = e*(k-j)+num//g
        l = 2*den if e == 1 else den
        for c in range(1 << m, 1 << ((H+e-1)//e), 2 << m):
            C = central(k, c, m, H, e, l)
            q = normlift(C, H, e, k)
            size += len(q)-1
            yield c, q
    assert size == 1 << (k-1)


@lru_cache(None)
def dyadic(k):
    """Return four Newton polynomials modulo 2^k."""
    n = 1 << k
    ps = list(factors(k))
    B = n-1-k
    modulus = 1 << (B+k+1)

    def at(y):
        a = times(y, ONE)
        for c, q in ps:
            v = ZERO
            for z in reversed(q):
                v = add(times(y-c, v), z)
            a = residue(mul(a, v), modulus)
        return a

    u = at(1)
    den, *other = mul(u, bar(u))
    assert not any(other) and valuation(den) == B
    inv = pow(den >> B, -1, n)
    data = []
    for y in range(n//2+1):
        a = twice_hamilton(mul(bar(u), at(y)))
        assert all(z % (1 << (B+1)) == 0 for z in a)
        data.append(tuple(((z >> (B+1))*inv) % n for z in a))
    result = []
    while data:
        result.append(data[0])
        data = [residue(sub(b, a), n) for a, b in zip(data, data[1:])]
    return tuple(result)


def odd(s):
    a, b = next((x, y) for x, y in product(range(s), repeat=2) if (1+x*x+y*y) % s == 0)
    u = (s+1)//2
    assert 1+a*a+b*b == s*((1+a*a+b*b)//s)
    # Verify the identity in the monomial basis, over Z.
    c, t = times(u, (1, -a, -b, 0)), times(u, (1, a, b, 0))
    v = u*u*((1+a*a+b*b)//s)
    assert norm(c) == norm(t) == s*v
    assert norm(add(c, t))-norm(c)-norm(t) == 1+s*(s+2-2*v)
    return c, t


def certificate(s):
    k = valuation(s)
    n = 1 << k
    if k == 0:
        return odd(s)
    d = dyadic(k)
    m = s//n
    if m == 1:
        return d
    o = odd(m)+(ZERO,)*(len(d)-2)
    return tuple(residue(add(a, times(n*pow(n, -1, m), sub(b, a))), s)
                 for a, b in zip(d, o, strict=True))


def local_tests():
    """Test all trace ranks on prescribed initial forms plus higher perturbations."""
    count = 0
    for e, t in product((1, 2, 4, 8), (1, 2, 4, 8)):
        l = 4*t if e == 1 else 2*e*t
        H = e+1 if e > 1 else 2
        C = [1 << (H*l//e)]+[0]*(l-1)+[1]
        if e == 1:
            C[l//2] = 1 << (H*l//2)
        for i in range(l):
            C[i] += (7*i-3) << (1+(l-i)*H//e)
        Q = normlift(C, H, e, 3)
        assert weight(sub(C, qnorm(Q)), H, e) >= H*l+4*e
        count += 1
    return count


def main():
    moduli = sorted(set(range(2, 130)) | {m << k for m in (1, 3, 5, 9) for k in range(1, 9)})
    total = sum(verify(certificate(s), s) for s in moduli)
    print(f"{len(moduli)} moduli, {total} Newton checks, {7*len(moduli)} exact lifts")
    print(local_tests(), "perturbed local factors and full trace ranks")
    print("dyadic exponents and degrees:", [(k, len(dyadic(k))-1) for k in range(1, 9)])


if __name__ == "__main__":
    main()
