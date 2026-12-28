"""Exact reference solver accompanying One versus Two Squares.

Use minimize(f, q, xs) for q <= 0 and minimize(..., equality=True) for q = 0.
Use minimize_parameter(f, j, vs) for polynomially parametrized quadratic fibres.
Use minimize_height(f, s, x, t, vs) for t >= s(x) or its graph.
Inputs are exact SymPy expressions. No numerical tolerance or search box is used.
See SOLVER.md for conventions, the termination arguments and examples.
"""

from collections import deque
from dataclasses import dataclass
from itertools import product
from math import gcd, isqrt, lcm

import sympy as S
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


STEP = S.Dummy("step", nonnegative=True, integer=True)
half = S.Rational(1, 2)


@dataclass(frozen=True)
class Result:
    """Point attains the minimum. Path escapes downwards or has constant cost."""

    flag: str = "empty"
    value: S.Rational | None = None
    point: tuple | None = None
    path: tuple | None = None

    @property
    def coercive(self):
        """Every real sublevel contains only finitely many lattice points."""
        return self.path is None


def _minimum(value, point, path=None):
    return Result("minimum", S.cancel(value), tuple(point), path)


def _descent(path):
    return Result("unbounded", path=tuple(path))


def _lift(result, mapping):
    def apply(z):
        return None if z is None else tuple(S.expand(a) for a in mapping(z))

    return Result(result.flag, result.value, apply(result.point), apply(result.path))


def _add_flat(result, path):
    if result.path is not None or result.flag == "empty":
        return result
    return _minimum(result.value, result.point, tuple(path))


def _choose(results):
    best, path = Result(), None
    for r in results:
        if r.flag == "unbounded":
            return r
        if r.flag == "minimum":
            if best.flag == "empty" or r.value < best.value:
                best = r
            if path is None:
                path = r.path
    return Result(best.flag, best.value, best.point, path)


def _integral_path(result):
    if result.path is None:
        return result
    polys = [_poly(v, STEP) for v in result.path]
    assert all(v.nth(0).is_Integer for v in polys) and any(v.degree() > 0 for v in polys)
    period = _denoms(c for v in polys for c in v.all_coeffs())
    path = tuple(v.as_expr().subs(STEP, period * STEP).expand() for v in polys)
    return Result(result.flag, result.value, result.point, path)


def _symbols(n):
    return tuple(S.Dummy() for _ in range(n))


def _col(xs):
    xs = list(xs)
    return S.Matrix(len(xs), 1, xs)


def _denoms(rationals):
    return lcm(*(int(S.denom(a)) for a in rationals))


def _primitive(v):
    """Clear a nonzero rational vector to a primitive integral vector."""
    w = v * _denoms(v)
    return w / gcd(*(int(a) for a in w))


def _expression(f, xs, degree=None):
    f = S.sympify(f)
    if (len(set(xs)) != len(xs) or any(not isinstance(x, S.Symbol) for x in xs)
            or STEP in xs):
        raise ValueError("expected distinct symbols, excluding STEP")
    if (not f.free_symbols.issubset(xs) or f.has(S.Float)
            or not f.is_polynomial(*xs)):
        raise ValueError("expected a polynomial in the supplied symbols without floats")
    p = S.Poly(f, *(xs or _symbols(1)), domain=S.QQ)
    if degree is not None and p.total_degree() > degree:
        raise ValueError("polynomial degree exceeds " + str(degree))
    return p.as_expr()


def _poly(f, x):
    return S.Poly(f, x, domain=S.QQ)


def _at(f, xs, values):
    return S.expand(f.xreplace(dict(zip(xs, values, strict=True))))


def _sq(v, A):
    return (v.T * A * v)[0]


def _quad(f, xs):
    """H, b, c for v^T H v + 2 b^T v + c. Other variables are parameters."""
    zero = dict.fromkeys(xs, S.S.Zero)
    grad = _col(f.diff(x) / 2 for x in xs)
    H = grad.jacobian(xs) if xs else S.zeros(0)
    return H.expand(), grad.xreplace(zero).expand(), f.xreplace(zero).expand()


def _split(M):
    """A unimodular change of columns, with the kernel last."""
    if M.is_zero_matrix:
        return 0, S.eye(M.cols)
    integral = DomainMatrix.from_Matrix(M * _denoms(M)).convert_to(S.ZZ)
    D, _, V = (a.to_Matrix() for a in smith_normal_decomp(integral))
    rank = sum(a != 0 for a in D.diagonal())
    return rank, V if rank < M.cols else S.eye(M.cols)


def _negative_dir(H):
    """Return an integral negative direction or None by symmetric elimination."""
    for i in range(H.rows):
        e = S.eye(H.rows)[:, i]
        if H[i, i] < 0:
            return e
        if H[i, i] == 0:
            for j in range(H.rows):
                if H[i, j]:
                    # e is isotropic. A cross term suffices.
                    return _primitive(S.eye(H.rows)[:, j] - e * (H[j, j] + 1) / (2 * H[i, j]))
    for i in range(H.rows):
        if H[i, i]:
            other = [j for j in range(H.rows) if j != i]
            row = H[[i], other]
            v = _negative_dir(H[other, other] - row.T * row / H[i, i])
            if v is None:
                return None
            return _primitive(v.row_insert(i, -row * v / H[i, i]))
    return None


def _ball(H, b, c, bound):
    """Enumerate a positive definite closed rational ellipsoid exactly."""
    if H.rows == 0:
        if c <= bound:
            yield (), c
        return
    inv = H.inv()
    centre = -inv * b
    slack = bound - c - b.dot(centre)
    if slack < 0:
        return
    i = min(range(H.rows), key=lambda j: inv[j, j])
    n, d = centre[i].as_numer_denom()
    radius = isqrt(int(S.floor(slack * inv[i, i] * d**2)))
    lo, hi = -((radius - n) // d), (n + radius) // d
    other = [j for j in range(H.rows) if j != i]
    for vi in range(int(lo), int(hi) + 1):
        bi = b[other, [0]] + H[other, [i]] * vi
        ci = c + 2 * b[i] * vi + H[i, i] * vi**2
        for v, cost in _ball(H[other, other], bi, ci, bound):
            yield v[:i] + (S.Integer(vi),) + v[i:], cost


def _fixed(H, b, c):
    neg = _negative_dir(H)
    if neg is not None:
        return _descent(STEP * neg)
    d, V = _split(H)
    coeff = V.T * b
    for i in range(d, H.rows):
        if coeff[i]:
            return _descent(-STEP * S.sign(coeff[i]) * V[:, i])
    B = V[:, :d]
    G, g = B.T * H * B, coeff[:d, :]
    z = (-G.inv() * g).applyfunc(lambda a: S.floor(a + half))
    bound = c + _sq(z, G) + 2 * g.dot(z)
    p, value = min(_ball(G, g, c, bound), key=lambda pair: pair[1])
    point = B * _col(p)
    path = tuple(point + STEP * V[:, d]) if d < H.rows else None
    return _minimum(value, point, path)


def _top_cubic(f, xs):
    """The total degree is <= 3, so the pure cubic is independent of parameters."""
    if not xs:
        return None
    top = sum((S.prod(x**e for x, e in zip(xs, mon)) * coef
               for mon, coef in S.Poly(f, *xs).terms() if sum(mon) == 3), S.S.Zero)
    if not top:
        return None
    point = []
    for x in xs:
        for a in range(4):
            g = top.xreplace({x: S.Integer(a)}).expand()
            if g != 0:
                point.append(a)
                top = g
                break
    return _descent(-STEP * S.sign(top) * _col(point))


def _unrestricted(f, xs):
    return _top_cubic(f, xs) or _fixed(*_quad(f, xs))


def _roots(f, x):
    p = _poly(f, x)
    if p.degree() <= 0:
        return ()
    return [pair for pair, _ in p.intervals(eps=S.Rational(1, 3))]


def _beyond(f, x):
    """A nonnegative integer strictly beyond every real root of a nonzero f."""
    return max([0] + [int(S.floor(b)) + 1 for _, b in _roots(f, x)])


def _samples(f, x):
    """Integer representatives on and on both sides of every real root."""
    pts = {0}
    for a, b in _roots(f, x):
        pts.update(range(int(S.floor(a)) - 1, int(S.ceiling(b)) + 2))
    return sorted(pts)


def _scalar(f, x):
    """Minimize a polynomial on the nonnegative integers."""
    p = _poly(f, x)
    if p.degree() <= 0:
        return _minimum(p.nth(0), (S.S.Zero,), (STEP,))
    if p.LC() < 0:
        return _descent((STEP,))
    candidates = (S.Integer(a) for a in _samples(f.diff(x), x) if a >= 0)
    arg = min(candidates, key=p.eval)
    return _minimum(p.eval(arg), (arg,))


def _negative_point(f, xs):
    """A negative witness to a quadratic on the full integer lattice, if any."""
    return _negative_point_from(_fixed(*_quad(f, xs)), f, xs)


def _negative_point_from(r, f, xs):
    if r.flag == "unbounded":
        g = _at(f, xs, r.path)
        j = _beyond(g, STEP)
        return tuple(z.subs(STEP, j) for z in r.path)
    return r.point if r.value < 0 else None


def _psd_tests(H):
    # All eigenvalues are real, so all roots of det(X I + H) are nonpositive
    # iff its coefficients are nonnegative.
    return (-H).charpoly().all_coeffs()[1:]


def _reduce(H, j):
    """Reduce an eventually semidefinite polynomial Gram form at infinity."""
    active, kernel = S.eye(H.rows), S.zeros(H.rows, 0)
    while True:
        G = (active.T * H * active).expand()
        for i in range(G.rows):
            if not G[i, i]:
                kernel = kernel.row_join(active[:, i])
                active.col_del(i)
                break
        else:
            if not G.rows:
                return active, kernel
            degrees = [int(_poly(a, j).degree()) for a in G.diagonal()]

            def lead(i, k):
                total = degrees[i] + degrees[k]
                return 0 if total % 2 else _poly(G[i, k], j).nth(total // 2)

            relations = S.Matrix(G.rows, G.rows, lead).nullspace()
            if not relations:
                return active, kernel
            alpha = _primitive(relations[0])
            k = max((i for i, a in enumerate(alpha) if a), key=degrees.__getitem__)
            new = S.zeros(H.rows, 1)
            for i, a in enumerate(alpha):
                if a and (degrees[k] - degrees[i]) % 2 == 0:
                    new += a * j**((degrees[k] - degrees[i]) // 2) * active[:, i]
            active[:, k] = new.expand()


def _cosets(V, j):
    """Keep one representative per distinct adj(V)r mod det(V) in Z[j]."""
    d = abs(int(V.det().expand()))
    assert d >= 1
    z = S.zeros(V.rows, 1)
    if d == 1:
        yield z
        return
    adj = V.adjugate().expand()
    seen, queue = set(), deque([z])
    while queue:
        r = queue.popleft()
        key = tuple(tuple(int(c) % d for c in _poly(a, j).all_coeffs()[::-1])
                    for a in adj * r)
        key = tuple(k[:next((i+1 for i in reversed(range(len(k))) if k[i]), 0)] for k in key)
        if key not in seen:
            seen.add(key)
            yield r
            for i in range(V.rows):
                queue.append(r + S.eye(V.rows)[:, i])


def _parts(f, j):
    num, den = S.cancel(f).as_numer_denom()
    return _poly(num, j), _poly(den, j)


def _degree_limit(f, j):
    n, d = _parts(f, j)
    assert n.degree() <= d.degree()
    return S.S.Zero if n.degree() < d.degree() else n.LC() / d.LC()


def _round_choices(centre, radius2, j, residue, step, cutoff):
    """Each choice is integer on its entire class. Coverage is needed only on the tail."""
    solo = radius2 is None
    num, den = _parts(centre + (half if solo else 0), j)
    quotient, remainder = num.div(den)
    period = _denoms(quotient.all_coeffs())
    P, R, D = (p.as_expr() for p in (quotient, remainder, den))
    # Ensure |R/D| < 1/period, and a fixed sign.
    cutoff(D, R, D + period * R, D - period * R)
    if not solo:
        lim = _degree_limit(radius2, j)
        L = 1 + isqrt(int(S.floor(lim)))
        n, d = _parts(radius2, j)
        cutoff(d.as_expr(), L**2 * d.as_expr() - n.as_expr())
    stride = lcm(step, period)
    for a in range(residue, stride, step):
        frac = S.frac(quotient.eval(a))
        if solo:
            lower = int(bool(frac == 0 and remainder.LC() * den.LC() < 0))
            yield P - frac - lower, a, stride
        else:
            # A pass using the exact squared error discards the eventual
            # impossibilities. Keep ties, including ties approached from below.
            for shift in range(-L - 1, L + 3):
                delta = shift - frac
                if delta**2 < lim:
                    yield P + delta, a, stride
                    continue
                gap = (n.as_expr() * D**2 - d.as_expr() * (delta * D - R)**2).expand()
                if _poly(gap, j).LC() * d.LC() < 0:
                    cutoff(gap)
                else:
                    yield P + delta, a, stride


def _candidates(j, G, b, c, offset, basis, residue, step, cutoff):
    """Enumerate enough feasible progressions to cover a minimum on each large fibre."""
    if not G.rows:
        k = S.Dummy()
        cost = c.subs(j, residue + step * k).expand()

        def lift(z):
            arg = residue + step * z[0]
            return (arg, *offset.subs(j, arg))

        yield _lift(_scalar(cost, k), lift)
        return
    i = max(range(G.rows), key=lambda k: _poly(G[k, k], j).degree())
    other = [k for k in range(G.rows) if k != i]
    if all(not G[k, i] for k in other):
        centre, radius2 = -b[i] / G[i, i], None
    else:
        # Independent unbiased adjacent rounding costs at most trace(G)/4.
        # Cauchy-Schwarz in G bounds the i-th displacement of every optimizer.
        row = G.inv()[i, :]
        centre, radius2 = -row.dot(b), S.cancel(G.trace() * row[i] / 4)
    for z, a, stride in _round_choices(centre, radius2, j, residue, step, cutoff):
        yield from _candidates(
            j, G[other, other], (b[other, [0]] + z * G[other, [i]]).expand(),
            (c + 2 * b[i] * z + G[i, i] * z**2).expand(),
            (offset + z * basis[:, i]).expand(), basis[:, other], a, stride, cutoff)


def _first_bad(H, j, *, both=False):
    for test in _psd_tests(H):
        for a in _samples(test, j):
            if (both or a >= 0) and test.subs(j, a) < 0:
                return S.Integer(a)
    return None


def _relevant(det, gap, j, stop):
    """All 0 <= a < stop with a singular fibre or real minimum below the incumbent."""
    bounds = {0, stop}
    for p in (gap, det):
        for i in _samples(p, j):
            if 0 <= i < stop:
                bounds.update((i, i+1))
    cuts = sorted(bounds)
    d, g = _poly(det, j), _poly(gap, j)
    for a, b in zip(cuts, cuts[1:]):
        if not d.eval(a) or g.eval(a) < 0:
            yield from range(a, b)


def _param(f, j, vs):
    H, b, c = _quad(f, vs)

    def at(a):
        result = _fixed(H.subs(j, a), b.subs(j, a), c.subs(j, a))
        return _lift(result, lambda z: (a, *z))

    bad = _first_bad(H, j)
    if bad is not None:
        return at(bad)
    A, K = _reduce(H, j)
    for h in (K.T * b).expand():
        if h:
            return at(_beyond(h, j))
    G = (A.T * H * A).expand()
    det = G.det().expand()
    start = _beyond(det, j)

    def finish(result):
        if K.cols:
            result = _add_flat(result, (S.S.Zero, *(STEP * K[:, 0].subs(j, 0))))
        return result

    # At nonsingular parameters this bordered determinant divided by det
    # gives the real minimum. At singular parameters always solve directly.
    linear = (A.T * b).expand()
    bordered = G.row_join(linear).col_join(linear.T.row_join(S.Matrix([[c]])))
    num = bordered.det().expand()
    p = _poly(num, j)
    if G.rows and p.degree() > _poly(det, j).degree() and p.LC() > 0:
        first = at(0)
        if first.flag == "unbounded":
            return first
        gap = (num - first.value * det).expand()
        stop = max(start, _beyond(gap, j))
        # The real minimum tends to +infinity. A short list suffices here,
        # otherwise use the general reduction below, even for a distant minimum.
        small = []
        for a in _relevant(det, gap, j, stop):
            if len(small) == 32:
                break
            small.append(a)
        else:
            return finish(_choose((first, _choose(at(a) for a in small if a))))

    def cutoff(*polys):
        nonlocal start
        start = max(start, *(_beyond(p, j) for p in polys))

    def solutions():
        for r in _cosets(A.row_join(K), j):
            g = (A.T * (H * r + b)).expand()
            h = (c + _sq(r, H) + 2 * b.dot(r)).expand()
            yield from _candidates(j, G, g, h, r, A, 0, 1, cutoff)

    best = _choose(solutions())
    if best.flag == "unbounded":
        return best
    if start:
        gap = (num - best.value * det).expand()
        exceptional = _choose(at(a) for a in _relevant(det, gap, j, start))
        best = _choose((best, exceptional))
    return finish(best)


def minimize_parameter(f, j, free):
    """Minimize on j >= 0, free in Z^m. Return coordinates in order (j, *free)."""
    vs = tuple(free)
    f = _expression(f, (j, *vs))
    if vs and S.Poly(f, *vs).total_degree() > 2:
        raise ValueError("degree in the free variables exceeds two")
    return _integral_path(_param(f, j, vs))


def _tails(f, x, vs):
    def solutions():
        yield _param(f, x, vs)
        back = _param(f.subs(x, -1 - x).expand(), x, vs)
        yield _lift(back, lambda z: (-1 - z[0], *z[1:]))

    return _choose(solutions())


def _base(f, x, t, s, vs, *, equality):
    """s is integral, nonlinear for inequalities, and x ranges over Z."""
    origin = S.S.Zero, s.subs(x, 0)
    top = _top_cubic(f, vs)
    if top:
        return _lift(top, lambda z: (*origin, *z))
    if equality:
        return _end(f, x, t, s, vs)

    def fibre(a, height):
        g = _at(f, (x, t), (a, height))
        return _lift(_fixed(*_quad(g, vs)), lambda z: (a, height, *z))

    H, b, _ = _quad(f, vs)
    A = H.diff(t)
    bad = _negative_dir(A)
    if bad is not None:
        start = origin[1]
        val = _sq(bad, H.subs({x: 0, t: start}))
        return fibre(0, start + max(0, 1 + S.floor(-val / _sq(bad, A))))
    bad_x = _first_bad(H.subs(t, s).expand(), x, both=True)
    if bad_x is not None:
        return fibre(bad_x, s.subs(x, bad_x))

    nw, V = _split(A)
    B = (V.T * H.subs(t, 0) * V).expand()
    C = B[nw:, nw:]
    assert not C.has(x)
    nu, W = _split(C)
    V = V * S.diag(S.eye(nw), W)
    dim = nw + nu
    kernel = V[:, dim:]
    drift = (kernel.T * b).expand()
    for h in drift:
        if h:
            for i, k in product(range(3), repeat=2):
                height = s.subs(x, i) + k
                if h.subs({x: i, t: height}):
                    return fibre(i, height)
            raise AssertionError("nonzero quadratic vanished on the test grid")
    basis = V[:, :dim]
    g = _at(f, vs, basis * _col(vs[:dim]))
    best = _normal(g, x, t, s, vs[:dim], nw)
    best = _lift(best, lambda z: (*z[:2], *(basis * _col(z[2:]))))
    if kernel.cols:
        best = _add_flat(best, (*origin, *(STEP * kernel[:, 0])))
    return best


def _end(f, x, t, height, vs):
    best = _tails(f.subs(t, height).expand(), x, vs)
    return _lift(best, lambda z: (z[0], height.subs(x, z[0]), *z[1:]))


def _vertical(f, x, t, s, vs, a):
    floor = s.subs(x, a)
    best = _param(_at(f, (x, t), (a, t + floor)), t, vs)
    return _lift(best, lambda z: (S.Integer(a), floor + z[0], *z[1:]))


def _normal(f, x, t, s, vs, nw):
    """Both remaining definite blocks may be empty. Solve in the original grid."""
    H, b, _ = _quad(f, vs)
    Ainv = H[:nw, :nw].diff(t).inv()
    Cinv = H[nw:, nw:].inv()
    d = (b.diff(t, 2) / 2).expand()
    if not d[nw:, :].is_zero_matrix:
        return _vertical(f, x, t, s, vs, 0)
    shift = (-t * Ainv * d[:nw, :]).col_join(S.zeros(len(vs)-nw, 1))
    sheared = _at(f, vs, _col(vs) + shift)
    _, linear, scalar = _quad(sheared, vs)
    a = scalar.coeff(t, 3)
    if a < 0:
        return _vertical(f, x, t, s, vs, 0)
    ell = linear.diff(t)
    p = _poly(s, x)
    falls = p.degree() % 2 or p.LC() < 0
    if a > 0:
        best = _end(f, x, t, s, vs)
        # At a superlinearly falling endpoint the leading cube descends.
        assert not falls or best.flag == "unbounded"
        if best.flag == "unbounded":
            return best
        cutoff = _positive_cutoff(
            x, t, s, nw, Ainv, Cinv, H, ell, linear.subs(t, 0), scalar, best.value)
        return _exceptional(best, f, x, t, s, vs, cutoff)

    u = Cinv * ell[nw:, :]
    b0 = (scalar.coeff(t, 2) - ell[nw:, :].dot(u)).expand()
    bad = _negative_point(b0, (x,))
    if bad is not None:
        return _vertical(f, x, t, s, vs, bad[0])
    assert not b0.has(x) and not u.has(x)
    drift = ell[:nw, :] - H[:nw, nw:] * u
    shift = (shift - (Ainv * drift).col_join(t * u)).expand()
    translated = _at(f, vs, _col(vs) + shift)
    slope = translated.coeff(t, 1)
    q0 = slope.xreplace(dict.fromkeys(vs, S.S.Zero)).expand()
    period = _denoms(shift.diff(t))
    flat = None
    cutoff = 0
    if b0:
        if falls:
            # A nonzero positive dH/dt fails at the bottom of this tail.
            assert not nw
            return _nearest(f, x, t, s, vs, -q0/(2*b0), period)
        if p.degree() == 2 and b0 * s.coeff(x, 2) + q0.coeff(x, 2) < 0:
            return _end(f, x, t, s, vs)
        derivative = (2 * b0 * s + q0).expand()
        cutoff = max(_beyond(derivative, x), _beyond(derivative.subs(x, -x), x))
    else:
        # The slope in the original lattice is quadratic in (x,t,v). Any
        # unrestricted witness can be lifted vertically by full periods.
        raw = _at(slope, vs, _col(vs) - shift)
        coords = (x, t, *vs)
        test = _fixed(*_quad(raw, coords))
        point = _negative_point_from(test, raw, coords)
        if point is not None or test.value == 0:
            x0, t0, *z = point if point is not None else test.point
            k = max(0, S.ceiling((s.subs(x, x0) - t0) / period))
            dt = period * (k + STEP)
            flat = (x0, t0 + dt, *(_col(z) + dt * shift.diff(t)))
            if point is not None:
                return _descent(flat)
    best = _choose(_end(f, x, t, s + k, vs) for k in range(period))
    if flat is not None:
        best = _add_flat(best, flat)
    return _exceptional(best, f, x, t, s, vs, cutoff)


def _exceptional(best, f, x, t, s, vs, cutoff):
    if best.flag == "unbounded":
        return best
    for a in range(1 - cutoff, cutoff):
        best = _choose((best, _vertical(f, x, t, s, vs, a)))
        if best.flag == "unbounded":
            break
    return best


def _positive_cutoff(x, t, s, nw, Ainv, Cinv, H, ell, r, scalar, minimum):
    """Find N such that t>s(x), |x|>=N has cost > max(0, endpoint minimum).

    The two lower bounds used here tend to a positive number and +infinity
    respectively. Only C and the definite part of dH/dt are inverted.
    """
    # Translate the constant block by C^(-1) r_u. Completion of the square
    # after rescaling w removes the remaining unbounded free coordinates.
    cu = Cinv * r[nw:, :]
    a = scalar.coeff(t, 3)
    q = (scalar.coeff(t, 1) - 2 * ell[nw:, :].dot(cu)).expand()
    c = (scalar.coeff(t, 0) - r[nw:, :].dot(cu)).expand()
    linear = (r[:nw, :] - H[:nw, nw:] * cu).expand()
    trace = S.sympify(H.trace()).subs(t, s)
    bound = minimum - trace/4 + a*s**2/2 - max(0, minimum)
    margin = a*s**4/2 - _sq(linear, Ainv)
    tests = [s, bound]
    for sign_q, sign_c in product((-1, 1), repeat=2):
        tests.append(margin + sign_q*q*s**2 + 2*sign_c*c*s)
    return max(1, *(_beyond(p.subs(x, sign*x), x) for p in tests for sign in (-1, 1)))


def _affine(f, t, vs, height, equality):
    if equality:
        if not height.is_Integer:
            return Result()
        return _lift(_unrestricted(f.subs(t, height), vs), lambda z: (height, *z))
    base = S.ceiling(height)
    top = _top_cubic(f, vs)
    if top:
        return _lift(top, lambda z: (base, *z))
    best = _param(f.subs(t, base+t).expand(), t, vs)
    return _lift(best, lambda z: (base + z[0], *z[1:]))


def _geometry(q, xs):
    """Unimodular coordinates. Return V, the rank, and either q(x) or t >= s(x)."""
    H, b, c = _quad(q, xs)
    if _negative_dir(H) is not None:
        raise ValueError("the quadratic part of q on the lattice must be positive semidefinite")
    rank, V = _split(H)
    coeff = V.T * b
    B = V[:, :rank]
    x = _col(xs[:rank])
    base = (_sq(x, B.T * H * B) + 2 * coeff[:rank, :].dot(x) + c).expand()
    ker = coeff[rank:, :]
    if ker.is_zero_matrix:
        return V, rank, False, base
    _, W = _split(ker.T)
    V = V * S.diag(S.eye(rank), W)
    linear = 2 * b.dot(V[:, rank])
    if linear > 0:
        V[:, rank] *= -1
        linear = -linear
    return V, rank, True, (-base/linear).expand()


def _transverse(base, xs, equality):
    for p, cost in _ball(*_quad(base, xs), S.S.Zero):
        if not equality or not cost:
            yield p


def _heights(s, xs, equality, period=1):
    """For x = p + stride*y, first height h(y) with h-h(0) divisible by period."""
    stride = period * _denoms(S.Poly(s, *(xs or _symbols(1))).coeffs())
    # Iterate lazily, including when only the first feasible residue is needed.
    for i in range(stride**len(xs)):
        p = tuple((i // stride**j) % stride for j in reversed(range(len(xs))))
        value = _at(s, xs, p)
        if equality and not value.is_Integer:
            continue
        h = _at(s, xs, _col(p) + stride * _col(xs)) + S.ceiling(value) - value
        yield p, stride, h.expand()


def _first_height(s, xs, equality):
    for p, stride, _ in _heights(s, xs, equality):
        return _col(p), stride, S.ceiling(_at(s, xs, p))
    return None


def _large_quadratic(f, xs, t, vs, s, equality, witness):
    """Any rank with a height, for total objective degree at most two."""
    p, step, floor = witness
    H, b, c = _quad(f, vs)
    coordinates = (*xs, t)

    def at(z, height):
        args = (*z, height)
        obj = _at(f, coordinates, args)
        return _lift(_fixed(*_quad(obj, vs)), lambda y: (*args, *y))

    if _negative_dir(H) is not None:
        return at(p, floor)
    r, V = _split(H)
    B, K = V[:, :r], V[:, r:]
    if not (K.T * b).expand().is_zero_matrix:
        # An affine form vanishing at p and the two bottom points along each
        # axis is zero. Its second differences first kill the t coefficient.
        for delta in (0, 1, 2):
            for i in range(len(xs)):
                z = p + delta * step * S.eye(len(xs))[:, i]
                ans = at(z, S.ceiling(_at(s, xs, z)))
                if ans.flag == "unbounded":
                    return ans
        raise AssertionError("nonzero affine drift vanished on a quadratic graph")
    G = B.T * H * B
    linear = B.T * b
    centre = (-G.inv() * linear).expand()
    reduced = (c + linear.dot(centre)).expand()
    a = reduced.coeff(t, 2)
    if a > 0:
        # On t >= s and t >= 0, b1 >= L - a*t/2 and c0 >= M - R*t.
        b1, c0 = reduced.coeff(t, 1), reduced.coeff(t, 0)
        lo = _unrestricted(b1 + a*s/2, xs).value
        R = 1
        while True:
            test = _unrestricted(c0 + R*s, xs)
            if test.flag == "minimum":
                break
            R *= 2
        upper = at(p, floor).value
        gap = a*t**2/2 + (lo - R)*t + test.value - upper
        end = _beyond(gap, t)

        def points():
            for z, _ in _ball(*_quad(s, xs), S.Integer(end)):
                height = _at(s, xs, z)
                if equality:
                    if height.is_Integer:
                        yield at(z, height)
                else:
                    for T in range(int(S.ceiling(height)), end+1):
                        yield at(z, S.Integer(T))
        return _choose(points())

    # Resolve the finite rounding costs by classes of (x,t). Within each class
    # optimizers may be translated by the integral difference of the centres.
    period = _denoms(centre.jacobian(coordinates))

    def progressions():
        for origin, stride, base in _heights(s, xs, equality, period):
            x0 = _col(origin)
            X = x0 + stride * _col(xs)
            for k in range(1 if equality else period):
                T = base + k
                start = (*x0, _at(T, xs, S.zeros(len(xs), 1)))
                y0 = _col(_fixed(*_quad(_at(f, coordinates, start), vs)).point)
                offset = y0 - B * centre.subs(dict(zip(coordinates, start, strict=True)))

                def lift(z):
                    mu = centre.subs(dict(zip(coordinates, z, strict=True)), simultaneous=True)
                    return (*z, *(offset + B * mu))

                if a < 0:
                    z = STEP * S.eye(len(xs))[:, 0]
                    yield _descent(lift((*(_col(origin)+stride*z), _at(T, xs, z))))
                    return
                slope = _at(reduced.coeff(t, 1), xs, X)
                if not equality:
                    bad = _negative_point(slope, xs)
                    if bad is not None:
                        args = (*(x0 + stride * _col(bad)), _at(T, xs, bad) + period*STEP)
                        yield _descent(lift(args))
                        return
                g = _at(reduced, coordinates, (*X, T))
                gap = _at(f, (*coordinates, *vs), (*start, *y0)) - _at(reduced, coordinates, start)
                best = _unrestricted((g + gap).expand(), xs)
                best = _lift(best, lambda z: lift((*(x0+stride*_col(z)), _at(T, xs, z))))
                if not equality and slope == 0:
                    best = _add_flat(best, lift((*x0, start[-1] + period * STEP)))
                yield best

    result = _choose(progressions())
    if K.cols:
        result = _add_flat(result, (*p, floor, *(STEP * K[:, 0])))
    return result


def _reduce_domain(f, q, xs, equality):
    V, rank, height, base = _geometry(q, xs)
    if not height:
        def pieces():
            for p in _transverse(base, xs[:rank], equality):
                free = xs[rank:]
                g = _at(f, xs, V * _col((*p, *free)))
                yield _lift(_unrestricted(g, free), lambda z: V * _col((*p, *z)))
        return _choose(pieces())
    g = _at(f, xs, V * _col(xs))
    if not rank:
        best = _affine(g, xs[0], xs[1:], base, equality)
        return _lift(best, lambda z: V * _col(z))
    if rank > 1:
        witness = _first_height(base, xs[:rank], equality)
        if witness is None:
            return Result()
        if S.Poly(g, *xs).total_degree() > 2:
            raise ValueError("cubic with a height and rank exceeding one is outside this solver")
        best = _large_quadratic(g, xs[:rank], xs[rank], xs[rank+1:], base, equality, witness)
        return _lift(best, lambda z: V * _col(z))
    x, t, *vs = xs
    best = _height_problem(g, x, t, base, tuple(vs), equality)
    return _lift(best, lambda z: V * _col(z))


def _lattice(xs, origin, basis):
    n = len(xs)
    p = S.zeros(n, 1) if origin is None else _col(origin)
    B = S.eye(n) if basis is None else S.Matrix(basis)
    if p.rows != n or B.rows != n or any(not h.is_Rational for h in (*p, *B)):
        raise ValueError("expected a rational origin and basis of the given ambient dimension")
    if B.rank() != B.cols:
        raise ValueError("the lattice columns must be independent")
    z = _symbols(B.cols)
    return z, p + B * _col(z)


@dataclass(frozen=True)
class Domain:
    """The fixed constraint, allowing arbitrarily many additional free coordinates."""

    rank: int
    height: bool
    point: tuple | None

    @property
    def decidable_with_free_coordinates(self):
        return self.point is None or not self.height or self.rank <= 1


def classify(q, variables, *, equality=False, origin=None, basis=None):
    """Return rank, kernel drift, feasibility witness and free-coordinate classification."""
    xs = tuple(variables)
    q = _expression(q, xs, 2)
    z, ambient = _lattice(xs, origin, basis)
    V, rank, height, base = _geometry(_at(q, xs, ambient), z)
    point = None
    if height:
        first = _first_height(base, z[:rank], equality)
        if first is not None:
            p, _, t = first
            point = (*p, t)
    else:
        point = next(_transverse(base, z[:rank], equality), None)
    if point is not None:
        point = tuple(V * _col((*point, *((0,) * (len(z) - len(point))))))
    return Domain(rank, height, point)


def minimize(f, q, variables, *, equality=False, origin=None, basis=None):
    """Minimize f on q <= 0 or q = 0 inside an affine rational lattice.

    The ambient vector is origin + basis * z for integral z. The columns of
    basis must be independent. Output coordinates are z, including for paths.
    The defaults are zero and the identity. Convexity and rank refer to the
    constraint restricted to this lattice. Rational coefficients only.
    """
    xs = tuple(variables)
    f, q = _expression(f, xs, 3), _expression(q, xs, 2)
    z, ambient = _lattice(xs, origin, basis)
    obj, constraint = (_at(h, xs, ambient) for h in (f, q))
    return _integral_path(_reduce_domain(obj, constraint, z, equality))


def _nearest(f, x, t, s, vs, centre, period):
    """When dH/dt = 0, take the nearest feasible height per translated grid."""
    def pieces():
        for r in range(period):
            first = s + r
            # The best step count is max(0, floor((centre-first)/period + 1/2)).
            neg = ((first - centre)/period - half).expand()
            for (a,), D, k in _heights(neg, (x,), False):
                base = a + D*x
                bottom = first.subs(x, base).expand()
                top = (bottom - period*k).expand()
                obj = f.subs(x, base).expand()
                for sign in (1, -1):
                    start = 0 if sign == 1 else -1
                    y = start + sign*x
                    h = k.subs(x, y).expand()
                    cutoff = _beyond(h, x)
                    for i in range(cutoff):
                        u = y.subs(x, i)
                        height = bottom if h.subs(x, i) >= 0 else top
                        v = height.subs(x, u)
                        fixed = _fixed(*_quad(_at(obj, (x, t), (u, v)), vs))
                        yield _lift(fixed, lambda z: (base.subs(x, u), v, *z))
                    tail = y.subs(x, x + cutoff)
                    height = bottom if h.subs(x, cutoff) >= 0 else top
                    v = height.subs(x, tail)
                    best = _param(_at(obj, (x, t), (tail, v)), x, vs)
                    yield _lift(best, lambda z: (base.subs(x, tail).subs(x, z[0]),
                                                 v.subs(x, z[0]), *z[1:]))

    return _choose(pieces())


def _height_problem(f, x, t, height, vs, equality):
    def classes():
        for (a,), period, s in _heights(height, (x,), equality):
            obj = f.subs(x, a + period*x).expand()
            best = _base(obj, x, t, s, vs, equality=equality)
            yield _lift(best, lambda z: (a + period*z[0], *z[1:]))

    return _choose(classes())


def minimize_height(f, height, x, t, free=(), *, equality=False):
    """Minimize a rational cubic over t >= height(x), or t = height(x).

    The height is any univariate rational polynomial, with no sign or degree
    condition. Coordinates of points and paths are (x, t, *free).
    """
    vs = tuple(free)
    f = _expression(f, (x, t, *vs), 3)
    height = _expression(height, (x,))
    if _poly(height, x).degree() <= 1:
        return minimize(f, height-t, (x, t, *vs), equality=equality)
    return _integral_path(_height_problem(f, x, t, height, vs, equality))
