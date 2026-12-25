"""Finite regressions for the fiber minimum and native double-root congruences."""
from exact import check
from fractions import Fraction
from itertools import product
from math import isqrt


def _fiber_probe(a, b, c):
    A = 3*a
    B = 3*a + 2*b
    D = B*B - 4*A*(a+b+c)
    if D <= 0:
        return None
    S = 1 + isqrt(D-1)
    h = S + (B-S) % (2*A)
    return (h-B)//(2*A)


def _prime_powers(a):
    p = 2
    while p*p <= a:
        e = 0
        while a % p == 0:
            a //= p
            e += 1
        if e:
            yield p,e
        p += 1
    if a > 1:
        yield a,1


def _double_integral(a,g):
    for p,e in _prime_powers(a):
        def val(x):
            x %= p**(3*e+1)
            if x == 0:
                return 3*e+1
            k = 0
            while x % p == 0:
                x //= p
                k += 1
            return k
        def m(j):
            return min(val(c)+j*k for k,c in enumerate(g))
        if m(e)-m(e-1) < 2:
            return False
    return True


def rank_fiber_checks():
    minima = 0
    native_contacts = 0
    nonnative_contacts = 0
    ties = 0
    for a,b,c in product(range(1,5),range(-15,16),range(-15,16)):
        def f(t):
            return ((a*t+b)*t+c)*t
        probe = _fiber_probe(a,b,c)
        for lo,hi in ((-6,8),(-1,5),(1,1),(4,10)):
            fiber = range(lo,hi+1)
            left = min(fiber,key=f)
            if lo<left<hi:
                check(probe == left, "rank-six fiber regression")
                if f(left)==f(left+1):
                    ties+=1
            candidates = [lo,hi]
            if probe is not None and lo<=probe<=hi:
                candidates.append(probe)
            check(f(left)==min(map(f,candidates)), "rank-six fiber regression")
            minima+=1
    for a in (1,2,3,4,6,8,9,12,18,24):
        for R,S in product(range(-a-1,a+2),repeat=2):
            # g(X)=(X-R)^2(X-S); F(t)=g(at)/a^2 is an integral cubic iff these
            # denominators divide its last two elementary symmetric functions.
            g=[-R*R*S,R*R+2*R*S,-2*R-S,1]
            if g[0]%(a*a) or g[1]%a:
                continue
            got=_double_integral(a,g)
            check(got==(R%a==0), "rank-six contact or band regression")
            native_contacts+=int(got)
            nonnative_contacts+=int(not got)
            b,c,d=g[2],g[1]//a,g[0]//(a*a)
            U=b*b-3*a*c
            r=Fraction(9*a*d-b*c,2*U) if U else Fraction(-b,3*a)
            check(r==Fraction(R,a), "rank-six contact or band regression")
    check(ties and nonnative_contacts, "rank-six contact or band regression")
    curved=0
    for u in range(32):
        for v in range(u+1):
            D=36*u*u-12*v-3
            check(abs(D-(6*u)**2)<=3*(1+6*u), "rank-six contact or band regression")
            for t in range(2*u+4):
                F=(t-u)**2*(t+2*u)+v*(t-u)
                check(F>=0 and (F==0)==(t==u), "rank-six contact or band regression")
                curved+=1
    return {"integer_fiber_minima":minima,"interior_ties":ties,
            "native_double_contacts":native_contacts,"nonnative_double_contacts":nonnative_contacts,
            "square_band_points":curved}


if __name__ == "__main__":
    print(rank_fiber_checks())
