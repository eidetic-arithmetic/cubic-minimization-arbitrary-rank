"""Exact tests for one-switch.md. Run with Python 3, no packages needed."""
from fractions import Fraction as F
from itertools import product


def positive(x):
    return max(0, x)


def check_endpoints():
    # S and S-2x²+t have positive definite tops. K has coordinates t,u.
    counts = [0]*4
    for b, d in [(1, 2), (2, 4), (1, 7), (3, 4), (2, 1)]:
        gamma = min(b, F(d, 2))
        beta = F(gamma, b)
        for x, v, t, u in product(range(-4, 5), repeat=4):
            S = 5*x*x + 2*(v*v+t*t+u*u+x*t+v*u)+3*x+u-7
            D = d*x*x+v*v
            ell = x-v+2*t+1
            q = D+ell-b*S
            delta = t-2*x*x
            s = max(S, S+delta)
            S0 = S+beta*delta
            G = (d-2*gamma)*x*x+v*v
            assert G >= 0 and (beta == 1 or G == v*v)
            ell0 = ell + gamma*t
            assert ell0 == b*S0+q-G
            R = gamma*(t-u)**2/2
            Q = t*t-u*u
            assert 0 <= R <= 2*gamma*(t*t+u*u)
            assert gamma*Q*Q <= 4*R*(t*t+u*u)
            C = t*R+x*Q+v*u*t-x*x*u-3*x**3+8*v*v-2
            c = C-S0*ell0
            w = beta*positive(-delta)+(1-beta)*positive(delta)
            assert w == s-S0 and w >= 0
            f = b*s*s+q*s+c
            assert f == S0*G+C+w*(b*S0+G+ell0+b*w)
            assert f == S*D+S*ell+c+positive(delta)*(b*S+D+ell+b*positive(delta))
            if t < 0:
                assert t*R+b*w*S0 == 2*gamma*x*x*S0+(-t)*(gamma*S0-R)
                counts[0] += 1
            elif d > 2*gamma:
                counts[1] += 1
            elif x*x > t:
                assert w >= beta*x*x
                counts[2] += 1
            else:
                assert abs(x*Q) <= t*R/2 + F(2, gamma)*(t*t+u*u)
                counts[3] += 1
    assert min(counts) > 0
    return counts


def check_escape():
    # Flat case. A failed sign, or an xQ term on the kernel of R.
    # Nonzero fixed offsets include the cost of rounding to a progression.
    count = 0
    for N, offset in product(range(100, 350), range(-4, 5)):
        x = -N
        t = 2*x*x+offset
        w = F(abs(offset), 2)
        v = 1
        for case in range(3):
            u = x**4+2 if case == 2 else 2*x*x+2
            R = [-u*u, (t-u)**2, t*t][case]
            Q = [0, t*t, u*u][case]
            S0 = 4*x*x+2*(v*v+t*t+u*u)+F(t, 2)
            f = S0*v*v+t*R+x*Q+w*(2*S0+v*v+2*w)
            assert f < -N**[6, 5, 9][case]//2
            count += 1
    return count


def check_repair():
    C = 128**2
    count = 0
    for X, M, t, u, offset in product(range(-3, 4), range(-3, 4), range(-8, 13),
                                      range(-3, 4), [0, 1, 19]):
        a = X*X + M*M
        rho = 1+a+t*t+u*u
        H = rho+positive(a-t)+offset
        cost = lambda j: C*j*(1+u*u)-M
        repaired = cost(max(a, t))
        phi = cost(t)+(C+1)*H*(H-rho)
        assert phi >= repaired+H*(H-rho)
        assert (phi == repaired) == (t >= a and offset == 0)
        count += 1
    return count


if __name__ == "__main__":
    print("endpoint identities by region", check_endpoints())
    print("negative paths", check_escape())
    print("rank two repairs", check_repair())
