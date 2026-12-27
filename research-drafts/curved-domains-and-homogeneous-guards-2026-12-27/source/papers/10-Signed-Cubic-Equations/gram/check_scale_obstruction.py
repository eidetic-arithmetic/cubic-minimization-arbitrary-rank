"""Exact arithmetic for scale-obstruction.md. No external packages needed."""
from fractions import Fraction as Q
from math import gcd, isqrt, floor


def norm(xs):
    return sum(x*x for x in xs)


def four_squares(n):
    assert n >= 0
    if not n:
        return [0]*4
    x = isqrt(n)
    while True:
        remainder = n-x*x
        if not remainder:
            return [x, 0, 0, 0]
        odd = remainder
        while odd % 4 == 0:
            odd //= 4
        if odd % 8 != 7:
            break
        x -= 1
    for y in range(isqrt(remainder), -1, -1):
        rest = remainder-y*y
        if rest % 4 == 3:
            continue
        for z in range(isqrt(rest), -1, -1):
            tail = rest-z*z
            if tail % 16 not in (0, 1, 4, 9):
                continue
            a = isqrt(tail)
            if a*a == tail:
                return [x, y, z, a]
    raise AssertionError("three-square search failed")


def inert_part(a):
    g = 1
    for p in range(2, a+1):
        h = 0
        while a % p == 0:
            a //= p
            h += 1
        if p % 4 == 3 and h % 2:
            g *= p
    return g


def local_pair(a):
    g = inert_part(a)
    for x in range(2*a):
        for m in range(2*a):
            t, rem = divmod(x*x+m*m, a)
            if not rem and gcd(t, a) == g:
                return x, m, t
    raise AssertionError(a)


def rounded(x, a, residue):
    return residue+a*round((x-residue)/a)


def c0(t, X, M):
    return X**3+M*t*t


def lift(a, k, lam, boundary=True, coeff=1):
    # A nonintegral real base, a cubic C_0 and terms using both Z entries in H.
    N = a**3+k*lam
    assert coeff == 1 or a == 1
    Xs, Ms, ts = local_pair(a) if boundary else (0, 0, 1)
    number = next(n for n in range(a)
                  if (ts*n+c0(ts, Xs, Ms)-lam) % a == 0)
    ws = four_squares(number)
    step = 2*k*a*a*coeff
    s = step*((1000+step-1)//step)
    q = s*s+1
    y = a*q
    X0, M0 = Q(3, 7), Q(-2, 5)
    i = floor(s*(a*X0-Xs)/(a*a))
    j = floor(s*(a*M0-Ms)/(a*a))
    while gcd(s*i+j, q) != 1:
        j += 1
    X = q*Xs+a*a*(s*i+j)
    M = q*Ms+a*a*(-i+s*j)
    assert (M-s*X) % q == 0 and gcd(X, q) == 1
    if boundary:
        t, rem = divmod(X*X+M*M, y)
        assert rem == 0 and (t-ts) % a == 0
    else:
        t = rounded(y*(1+X0*X0+M0*M0), a, ts)
        assert y*t > X*X+M*M
    w = [rounded(y*x, a, z) for x, z in zip(
        [Q(1, 3), Q(-1, 5), 0, Q(2, 3)], ws, strict=True)]
    while gcd(w[0], q) != 1:
        w[0] += a
    Z1 = rounded(2*Q(y, 7), a, 0)
    Z2 = rounded(-Q(y, 4), a, 0)

    def G():
        table = t*norm(w)-2*w[0]*(X*Z1+M*Z2)
        H = Z1*Z1+Z2*Z2+2*t*X-512*coeff*y*y
        return coeff*table+c0(t, X, M)+y*H

    target, rem = divmod(N-y**3, k)
    assert rem == 0 and (G()-target) % a == 0
    delta = (target-G())*pow(-2*coeff*a*w[0]*X, -1, q) % q
    d2, d1 = divmod(delta, s)
    assert 0 <= d1 <= s and 0 <= d2 <= s
    Z1 += a*d1
    Z2 += a*d2
    assert (target-G()) % y == 0
    amount = (target-G())//y
    assert amount > 0
    r = four_squares(amount)
    assert y**3+k*(G()+y*norm(r)) == N
    return y


def cube_checks():
    count = 0
    for p, e in ((3, 4), (3, 5), (3, 6), (7, 4), (11, 4)):
        k = p**e
        roots = {a**3 % k for a in range(k)}
        next_roots = {a**3 % (k*p) for a in range(k*p)}
        for u in range(1, p**(e-2)):
            if u % p == 0:
                continue
            target = u*p**3
            if target % k not in roots:
                continue
            lifts = (target in next_roots)
            assert lifts == (p != 3 or e > 4 or u % 9 in (1, 8))
            count += 1
    assert (54-(-3)**3) % 81 == 0
    assert all((54-x**3) % 243 for x in range(243))
    assert 6**3+81*(214-6**3) == 54
    return count


if __name__ == "__main__":
    print("extra cube conditions", cube_checks())
    for a in range(1, 101):
        x, m, t = local_pair(a)
        assert x*x+m*m == a*t and gcd(t, a) == inert_part(a)
    print("fixed local pairs", 100)
    scales = [lift(a, k, -5*inert_part(a)) for a in range(1, 21) for k in (1, 4)]
    scales += [lift(a, 2, 1, False) for a in range(1, 21)]
    scales += [lift(1, k, 0, coeff=128**2) for k in (1, 2, 3)]
    print("exact integral lifts", len(scales), "largest scale", max(scales))
