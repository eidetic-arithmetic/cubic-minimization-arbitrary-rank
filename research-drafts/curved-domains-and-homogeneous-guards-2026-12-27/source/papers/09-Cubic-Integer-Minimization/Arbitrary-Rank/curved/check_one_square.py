"""Exact finite tests for one-square.md. Only Python's standard library is needed."""
from fractions import Fraction as Q
from random import Random

rng = Random(1277)


def scalar_minimizers():
    # G(j) = [[1,j^2],[j^2,j^4+j+1]] has singular leading matrix
    # after scaling. The new vector e2-j^2 e1 has odd degree one.
    count = 0
    for j in range(1, 13):
        for alpha in range(-13, 14):
            for beta in range(-9, 10, 3):
                def f(x, y):
                    return (5*(x*x+2*j*j*x*y+(j**4+j+1)*y*y)
                            - 2*alpha*x-2*(j*j*alpha+beta*(j+1))*y)

                s, u = round(Q(alpha, 5)), round(Q(beta, 5))
                best = f(s-j*j*u, u)
                assert best == (5*s*s-2*alpha*s+(j+1)*(5*u*u-2*beta*u))
                # Test the original (non-orthogonal) lattice and the full
                # local grid in the transformed coordinates.
                for y in range(-4, 5):
                    for x in range(-6, 7):
                        assert f(x, y) >= best and f(x-j*j*y, y) >= best
                count += 1
    return count


def cosets():
    # A changing integer null line and a leading relation of index three.
    count = 0
    for j in range(40):
        # Gram norm = (3*x+j*y)^2, vector (-j,3) has norm zero.
        for c in range(-13, 14):
            best = min((3*x+j*y-c)**2 for y in range(3)
                       for x in [round(Q(c-j*y, 3))])
            assert best == (int(c % 3 != 0) if j % 3 == 0 else 0)
            # Rational center with negative proper part on integral classes.
            assert (Q(j*j, 3)-Q(1, 4*j+5))//1 == j*j//3-int(j % 3 == 0)
            count += 1
    return count


def rounding():
    # H=[[t,x],[x,1]] has a varying kernel at t=x^2.
    def f(x, t, w, u):
        return (3*t**3+(2*x-1)*t**2+(x*x-3)*t+x**3+1
                + 2*(t*(x-1)+x*x+4)*w+2*(t*x-x*x)*u
                + t*w*w+2*x*u*w+u*u)

    count = 0
    for _ in range(1600):
        x = rng.choice([-1, 1])*rng.randrange(10, 1000)
        s = x*x
        t = s+rng.randrange(1, 50*s)
        w = Q(rng.randint(-5*t, 5*t))+Q(t, 7)
        u = round(-x*w-t*x+x*x-Q(t, 3))+Q(t, 3)
        W, U = w/t, u/t
        coeff = (3+W*W
                 - ((x*x-3)+2*(x*x+4)*W-2*x*x*U)/(s*t)
                 - Q((s+t)*(x**3+1), s*s*t*t))
        assert coeff > Q(3, 2)
        assert f(x, t, w, u)/(t*t)-f(x, s, s*W, s*U)/(s*s) == (t-s)*coeff

        y, z = s*W-Q(s, 7), s*U-Q(s, 3)
        fy, fz = y % 1, z % 1
        mean = sum(weight1*weight2*f(x, s, y-fy+i+Q(s, 7), z-fz+k+Q(s, 3))
                   for i, weight1 in enumerate((1-fy, fy))
                   for k, weight2 in enumerate((1-fz, fz)))
        assert mean-f(x, s, s*W, s*U) == s*fy*(1-fy)+fz*(1-fz)
        assert mean <= f(x, s, s*W, s*U)+Q(s+1, 4)
        count += 1
    return count


def vertical():
    # After all shifts, b_0=2 and q02=-2. Test the limiting zero
    # quartic, and the importance of preserving the height residue.
    count = 0
    for x in range(-50, 51):
        for a in range(15):
            s = x*x
            t = s+(a-s) % 15
            for k in range(-5, 6):
                w = Q(k)+Q(t, 3)+Q(x, 5)
                assert (w-Q(t+15, 3)-Q(x, 5)).denominator == 1
                slope = w*w-2*x*x+x+3
                assert 2*(t+15)**2+(t+15)*slope > 2*t*t+t*slope
                count += 1
    return count


if __name__ == "__main__":
    for test in (scalar_minimizers, cosets, rounding, vertical):
        print(test.__name__, test())
