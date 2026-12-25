"""Compare truncated binomial powers, trace readout and full powering."""
from math import comb
from random import Random
from check_gates import ONE, ROOT, power, mul, add


def trace(v):
    return 3*v[0] + 2*v[2]


def quadratic(v, modulus):
    # 2q = Tr(v)^2 - Tr(v^2).
    return (trace(v)**2 - trace(mul(v, v, 2*modulus))) // 2 % modulus


def data(B):
    M = 1 << B
    H = 4*M
    h0 = tuple((x-y)//4 for x, y in zip(power(ROOT, 14, 1 << 30), ONE))
    bh = ONE
    mod = H*M
    e = ONE
    for i in range(1, B+1):
        bh = mul(bh, h0, mod)
        e = tuple(x % mod for x in add((1, e), (comb(M, i)*4**i, bh)))
    assert e == power(ROOT, 14*M, mod)
    assert all((a-b) % H == 0 for a, b in zip(e, ONE))
    h = tuple((a-b)//H for a, b in zip(e, ONE))
    lam = quadratic(h, M) * pow(h[2], -2, M) % M
    assert lam & 1
    return H, lam, h[2]


def verify():
    rng = Random(13518)
    checks = 0
    for B in list(range(1, 13)) + [32, 64, 128, 256, 512]:
        H, lam, b0 = data(B)
        M = H//4
        mod = H*H*M
        e = power(ROOT, 14*M, mod)
        for x in range(M) if B <= 12 else (rng.randrange(-M, M) for _ in range(100)):
            k = x*pow(b0, -1, M) % M + M*rng.randrange(4*M)
            u = power(e, k, mod)
            w = tuple((a-b)//H for a, b in zip(u, ONE))
            assert (w[2]-x) % M == 0
            for y in (x*x, x*x+M, x*x-1, x*x+M//2):
                assert ((trace(w)+H*lam*y) % (H*M) == 0) == ((y-x*x) % M == 0)
                checks += 1
    return checks


if __name__ == "__main__":
    print("Trace readout passed", verify(), "tests")
