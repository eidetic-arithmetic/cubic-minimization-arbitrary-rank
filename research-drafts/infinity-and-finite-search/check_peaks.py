"""Checks for peaks.md. No numerical input to the proof.

Run with leancap-run python3 -B check_peaks.py.
The late-layer checks enclose the real powers by integer intervals.
Only the final comparisons of integral formulas are floating point.
"""

from bisect import bisect_left, bisect_right
from itertools import product
from math import exp, floor, isclose, log, log1p

UNITS = {2: (1, 1, 1), 3: (4, 3, 2)}
U = 1 + 2**(1/3) + 2**(2/3)
V = 4 + 3*3**(1/3) + 2*3**(2/3)
a, b = log(U), log(V)
alpha = a/b


def norm(d, x, y, z):
    return x**3 + d*y**3 + d**2*z**3 - 3*d*x*y*z


def units(d, limit):
    u, v, w = UNITS[d]
    # Rational enclosures of the cube roots verify the search boxes.
    r = {2: 1259921, 3: 1442249}[d]
    D = 10**6
    assert r**3 < d*D**3 < (r+1)**3
    top = u*D**2 + v*(r+1)*D + w*(r+1)**2
    assert tuple((top + 2*D**2)//(3*r**i*D**(2-i)) for i in range(3)) == (u, v, w)
    if d == 3:
        assert u*D**2 + v*r*D + w*r*r > 124869*D**2//10000
    assert [xyz for xyz in product(range(u+1), range(v+1), range(w+1))
            if norm(d, *xyz) == 1] == [(1, 0, 0), UNITS[d]]
    x, y, z = 1, 0, 0
    for _ in range(limit):
        assert 0 <= min(y, z) <= max(y, z) <= x
        yield x
        x, y, z = (u*x + d*(v*z + w*y), v*x + u*y + d*w*z, w*x + v*y + u*z)


def exact_layers(xs, ys, start=0):
    for n in range(start, len(xs)):
        x = xs[n]
        for m in range(bisect_left(ys, (x+1)//2), bisect_right(ys, 2*x)):
            yield n, m, bisect_right(xs, x) - bisect_left(xs, abs(x-ys[m]))


def late_checks(xs, ys):
    """Prove the ideal layer decisions on a finite range by (1).

    For h=n-k we have U^(n-h) compared against |U^n-V^m|.
    The three enclosing intervals have total uncertainty at most 6.
    """
    for n in range(12, len(xs)):
        x = xs[n]
        m = floor(n*alpha + 0.5)  # candidate only
        y = ys[m]
        # Check the nearest index by exact bounds with V > 12.4869.
        assert 10000*(3*max(x, y)+2)**2 < 124869*(3*min(x, y)-2)**2
        assert abs(2*y-x) > 2 and abs(y-2*x) > 2
        if x <= 2*y and y <= 2*x:
            k = bisect_left(xs, abs(x-y))
            assert k >= 2
            assert xs[k-1]+2 < abs(x-y) < xs[k]-2
            # No extra j>n because |U^n-V^m| is already larger than 1.
            assert 3*abs(x-y)-4 > 1
            yield n, m, n-k+1


def check_jumps():
    xs = list(units(2, 4097))
    ys = list(units(3, 2200))
    assert ys[-1] > 2*xs[-1]
    layers = list(exact_layers(xs, ys))
    assert list(late_checks(xs, ys)) == list(exact_layers(xs, ys, 12))
    print("Leading decisions certified over exponents 12 through 4096.")
    assert (1529, 816, 8) in layers

    # Direct enumeration of the unit tuples and interval indices against
    # the jump count at every early threshold and its two adjacent radii.
    small = list(exact_layers(xs[:15], ys))
    for ell in (1, 2, 3):
        for h in sorted({max(xs[n], ys[m]) for n, m, _ in small}):
            for radius in (h-1, h, h+1):
                exact = sum((xs[n]+1)*k**ell for n, m, k in small
                            if max(xs[n], ys[m]) <= radius)
                brute = 0
                for x in xs[:15]:
                    if x > radius:
                        continue
                    for y in ys[:bisect_right(ys, radius)]:
                        if 2*y < x:
                            continue
                        indices = [i for i, z in enumerate(xs[:15]) if abs(x-y) <= z <= x]
                        for _ in product(indices, repeat=ell):
                            brute += x+1
                assert exact == brute
    print("All early integer jumps and both neighbors agree for 1, 2 and 3 extra blocks.")


def multiplicity(phase):
    u = phase - floor(phase + 0.5)
    ratio = exp(-b*u)
    if u == 0 or not 0.5 < ratio < 2:
        return 0
    return 1 + floor(-log(abs(1-ratio))/a)


def check_law():
    q = 1/U
    for ell, ref in ((1, 0.55295149870138), (2, 1.10109363136376),
                     (3, 2.78109406587937)):
        mean = sum((j**ell-(j-1)**ell) * (
            -log1p(-min(0.5, q**(j-1))) + q**(j-1)/(1+q**(j-1)))
            for j in range(1, 70))/a/b
        assert isclose(mean, ref, rel_tol=1e-12)
        previous = sum(q**j * multiplicity(-j*alpha)**ell for j in range(1, 50))
        for d in (0, 0.1, 0.5, 1):
            exact = sum(q**(d+i)*(d+i) for i in range(100))
            assert isclose(exact, q**d*(d/(1-q) + q/(1-q)**2), rel_tol=1e-13)
        print(f"{ell} extra blocks, logarithmic mean {mean:.10f}, previous terms {previous:.10f}")

    # Independent direct quadrature of (4) and the mean integral.
    size = 60000
    prior = jump = 0
    for h in range(size):
        u = (h+0.5)/size - 0.5
        k = multiplicity(u)
        start = max(0, -b*u)
        prior += sum(q**j * multiplicity(u-j*alpha) for j in range(1, 18))
        jump += k*(exp(-start)-q)
    assert abs(((1-q)*prior+jump)/(a*size) - 0.5529514987) < 0.0005
    print("Mean from the time profile agrees with the superlevel series.")


if __name__ == "__main__":
    check_jumps()
    check_law()
