"""Integer tests for penalties, rounded boundary and one-paraboloid reductions."""
from math import isqrt
from random import Random

rng = Random(227)


def draw():
    return rng.randrange(-20, 21)


def smooth(a):
    # Ceil((a+sqrt(a*a+1)-1)/2) using integer arithmetic.
    d = a*a+1
    root = isqrt(d)
    return (a-1+root+int(root*root < d)+1)//2


def penalty():
    count = 0
    for _ in range(3000):
        x, t, w, z, L = (draw() for _ in range(5))
        s, u = x*x, w*w
        rho = s+t*t+u+z*z
        a = s-t
        assert smooth(a) == max(0, a)
        R = t*u-2*x*z*w+z*z+L*L
        for scale in (1, 57):
            for slack in (0, 1, 10**10):
                d = max(a, 0)+slack
                H = scale*rho+d
                for c in (2, 122):
                    left = c*R+(c+2)*H*(H-scale*rho)
                    right = c*(max(-a, 0)*u+(z-x*w)**2+L*L)+2*H*d
                    assert left >= right >= 0
                    if left <= 1:
                        assert H == scale*rho and t >= s
                    count += 1
    return count


def curve():
    # Exact zero of P=x-3 with one multiplication amplifier, a=12+x^2.
    x, B, K = 3, 12, 7
    t = x*x
    a = B+t
    C = K*K+1
    base = (1, x, a, x*a)
    values = []
    for q in range(15):
        k, h, w0, w1 = w = tuple(q*v for v in base)
        Z = [x*v for v in w]
        rho = t+t*t+sum(v*v for v in (*w, *Z))
        L = (h-Z[0], w0-B*k-Z[1], w1-Z[2], w1-3*w0)
        R = (t*sum(v*v for v in w)-2*x*sum(z*v for z, v in zip(Z, w))
             + sum(v*v for v in (*Z, *L)))
        J = t*t+t+C*R-k*k
        assert J == t*t+t-q*q
        assert J+(C+2)*(rho+1) > J
        values.append(rho)
    assert len({z-2*y+x for x, y, z in zip(values, values[1:], values[2:])}) == 1
    assert values[1] > values[0]


def endpoint():
    # s=(v-u)^2+u^2-3v+1 and D=v^2. Vary all lower terms.
    for _ in range(1200):
        u, v, b, c, d, e = (draw() for _ in range(6))
        b = 1+abs(b)
        s2 = (v-u)**2+u*u
        s = s2-3*v+1
        q = v*v-b*s2+c*u+d*v+e
        # The exceptional finite portion can require a higher endpoint.
        lo = max(s, (-q)//(2*b))
        best = min(b*h*h+q*h for h in (lo, lo+1))
        if 2*b*s+q >= 0:
            assert best == b*s*s+q*s
        assert best == min(b*h*h+q*h for h in range(s, lo+4))

        def value(r):
            y = (v-r)**2+r*r
            return (y-3*v+1)*(v*v+b*(1-3*v)+c*r+d*v+e) + v*r*r-2*c*r**3

        # After removal of the pure u^3 there is a quadratic on each slice.
        assert value(u+3)-3*value(u+2)+3*value(u+1)-value(u) == 0


if __name__ == "__main__":
    count = penalty()
    curve()
    endpoint()
    print(count, "penalty tests, one quadratic escape, 1200 endpoint tests")
