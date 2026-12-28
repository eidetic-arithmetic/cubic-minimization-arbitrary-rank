"""Independent witness checks and regression cases for one_square.py."""

from itertools import product
from math import isqrt
from random import Random

import sympy as S

from one_square import STEP, minimize, minimize_parameter

x, t, u, v, w, y, z, j = S.symbols("x t u v w y z j")


def sub(f, xs, p):
    return S.sympify(f).xreplace(dict(zip(xs, p, strict=True))).expand()


def check(result, xs, f, q, expected, coercive, equality=False):
    """Check outputs by direct substitution. No solver sign or lattice routines here."""
    if expected is None:
        assert result.flag == "empty", (result, f, q)
        assert result.value is result.point is result.path is None
    elif expected == -S.oo:
        assert result.flag == "unbounded", (result, f, q)
        assert result.value is result.point is None
    else:
        assert result.flag == "minimum" and expected == result.value, (result, f, q)
        assert all(S.sympify(c).is_Integer for c in result.point)
        assert sub(f, xs, result.point) == result.value
        g = sub(q, xs, result.point)
        assert g == 0 if equality else g <= 0
    assert result.coercive == coercive, (result, f, q)
    if not coercive:
        p = [S.Poly(c, STEP, domain=S.ZZ) for c in result.path]
        assert any(a.degree() > 0 for a in p)
        g = S.Poly(sub(q, xs, result.path), STEP, domain=S.QQ)
        if equality:
            assert g.is_zero
        else:
            # All the test paths satisfy the stronger real-ray constraint.
            # Check by a square-free decomposition and Sturm root counts.
            assert g.eval(0) <= 0 and g.LC() <= 0
            for factor, exponent in g.sqf_list()[1]:
                if exponent % 2:
                    assert factor.count_roots(0, S.oo) == int(factor.eval(0) == 0)
        h = S.Poly(sub(f, xs, result.path), STEP, domain=S.QQ)
        if expected == -S.oo:
            assert h.degree() > 0 and h.LC() < 0
        else:
            assert h.degree() <= 0 and h.nth(0) >= expected


def param_cases():
    # Losing a coset, conditioning in the wrong order, erasing a signed
    # proper remainder, an isolated bad fibre, a moving kernel and both parities.
    yield (2*v + j*w - 1)**2 + (j-1)**2, (v, w), 0, False
    yield (w-j*v)**2 + j**2*(v-S.Rational(1, 3))**2 + (j-7)**2, (v, w), 5, False
    yield (j+2)*(2*v-j+1)**2 + 8*v + 200*(j-100)**2, (v,), 494, True
    yield (j-3)*(j-5)*v**2, (v,), -S.oo, False
    yield (j-3)**2*v**2 + v, (v,), -S.oo, False
    yield (j-3)**2*v**2 + j, (v,), 0, False
    yield (1+j)*(w-j*v)**2 - j**2*v, (w, v), -S.oo, False
    yield (j+1)**2*v**2 + 2*(j+1)*v*w + w**2 + j, (w, v), 0, False
    yield (j+1)*(v-j*w)**2 + (2*w-3)**2 + (j-99)**2, (w, v), 1, True
    yield (1+j)*(2*v-j)**2 + (2*w-v)**2 - j, (v, w), -S.oo, False
    yield (1+j)*(2*v-j)**2 + (2*w-v)**2, (v, w), 0, False
    yield j*(2*v-j)**2 + w**2 + j**3 - 1, (w, v), -1, False
    yield (j**3-j+1)*(v-j**2)**2 + (j-20)**4, (v,), 0, True
    yield 7, (), 7, False
    yield (j-3000)**2 + S.Rational(1, 9), (), S.Rational(1, 9), True
    yield -(j+1)**8, (), -S.oo, False
    # Actual escape must follow the entire chain to defeat the other squares.
    for d in range(1, 6):
        vs = S.symbols("y0:" + str(d))
        h = (vs[0]-j)**2 + sum((b-j*a)**2 for a, b in zip(vs, vs[1:]))
        yield h - j, vs, -S.oo, False
        yield h + (j-8)**2, vs, 0, True


def check_param():
    for count, (f, vs, value, coercive) in enumerate(param_cases(), 1):
        r = minimize_parameter(f, j, vs)
        check(r, (j, *vs), f, -j, value, coercive)
    print(f"parameter lemma: {count} cases including five chain lengths", flush=True)


def domain_cases():
    q = x**2 - t
    # An interior residue is essential, even though every height is allowed.
    cost = (2*v-t)**2 + (x-1)**2
    yield cost, q, (x, t, v), False, 0, False
    yield cost, q, (x, t, v), True, 1, True
    # Only the translates with a half-integer shifted w occur at odd heights.
    yield t*(2*w-t)**2 - t, q, (x, t, w), False, -S.oo, False
    yield t*(2*w-t-1)**2, q, (x, t, w), False, 0, False
    yield t*(2*w-t-1)**2 + t + w**2, q, (x, t, w), False, 0, True
    # A negative witness in the unrestricted slope problem needs to be
    # lifted far above height zero. Check the compensating translations too.
    cost = t*((x-23)**2 + (2*w-t-1)**2 - 1) + (3*u+t)**2
    yield cost, q, (x, t, w, u), False, -S.oo, False
    # Borderline quartic cancellation and a finite vertical exception.
    yield t*(t-x**2)+v**2, q, (x, t, v), False, 0, False
    yield t*(t-x**2-1), q, (x, t), False, -S.oo, False
    yield t*(t-x**2)+x**2, q, (x, t), False, 0, True
    yield t**2-8*t+x**2, q, (x, t), False, -16, True
    yield t**2-2*t*x**2, q, (x, t), False, -S.oo, False
    yield t**2+2*x*t*u+u**2, q, (x, t, u), False, -S.oo, False
    yield t**3+3*t**2*v+t*v**2, q, (x, t, v), False, -S.oo, False
    yield t**3+2*t**2*u+u**2, q, (x, t, u), False, -S.oo, False
    # Singular endpoint, negative finite optimum and no uniform curvature.
    yield t*w**2+2*x*w*u+u**2+t**3-9, q, (x, t, w, u), False, -9, False
    yield t**3 + x**2 + 2*x*t*w + t*w**2, q, (x, t, w), False, 0, False
    yield t**3 + u**2 + 2*x**2*u, q, (x, t, u), False, 0, True
    yield t**3 - 6*t**2+x, q, (x, t), False, -34, True
    yield (t-4)**2*(t+1)-20, q, (x, t), False, -20, True
    yield t**3 - t**2, q, (x, t, w), False, 0, False
    yield -t**3, q, (x, t), False, -S.oo, False
    yield t - v**2*t, q, (x, t, v), False, -S.oo, False
    yield (x-5)**2 + (t-7)*w**2, q, (x, t, w), False, -S.oo, False
    yield x*v**2 + t + u**2, q, (x, t, v, u), False, -S.oo, False
    yield x*(x-1)*w + t, q, (x, t, w), False, -S.oo, False
    yield (x**2-t)*w + x**2, q, (x, t, w), True, 0, False
    yield (x**2-t)*w + x**2, q, (x, t, w), False, -S.oo, False
    yield t + v**2, q, (x, t, v, w), False, 0, False
    yield v*w*(v-w)+t, q, (x, t, v, w), False, -S.oo, False
    yield t**2, x**2+1-2*t, (t, x), True, 1, True
    yield x**2, 2*x**2+1-2*t, (x, t), True, None, True
    yield -x**2+t, 2*x**2+1-2*t, (x, t), False, 1, False
    yield x**2+v**2, (x+3*v)**2+2*x-7*v+5, (x, v), True, 2, True
    yield x**2+t**2, t**2+3*x-10, (t, x), True, 8, True
    yield t+x**2+x, t-3, (x, t), True, 3, True
    yield t+x**2+x, t-3, (x, t), False, -S.oo, False
    yield v**3, 3*t-5, (t, v), True, None, True
    yield v**3, 3*t-5, (t, v), False, -S.oo, False
    yield t, 5-3*t, (t,), False, 2, True
    yield x*x+t*t+u*u, (x-2)**2+(t+1)**2-1, (x, t, u), True, 2, True
    yield x**2-2*x, (x+3*v)**2-4, (x, v), False, -1, True
    yield v**3, x**2+t**2-3, (x, t, v), True, None, True
    yield 1, 0, (), True, 1, True
    yield -2, 1, (), False, None, True
    yield 2, 0, (v,), False, 2, False
    yield u, 0, (v, u), False, -S.oo, False


def check_domains():
    for count, (f, q, xs, eq, value, coercive) in enumerate(domain_cases(), 1):
        r = minimize(f, q, xs, equality=eq)
        check(r, xs, f, q, value, coercive, eq)
    print(f"convex domains: {count} cases including all height branches", flush=True)


def check_lattices():
    xs = (x, y, t)
    B = S.Matrix([[1, 0], [2, 0], [0, 3]])
    p = S.Matrix([S.Rational(1, 2), 1, -1])
    q = x**2 + y**2 - t
    f = (x-1)**2+t
    lattice = dict(origin=p, basis=B)
    for eq, cost in [(False, S.Rational(9, 4)), (True, None)]:
        ans = minimize(f, q, xs, equality=eq, **lattice)
        a = p+B*S.Matrix([u, v])
        check(ans, (u, v), sub(f, xs, a), sub(q, xs, a), cost, True, eq)
    ans = minimize(-t, q, xs, **lattice)
    check(ans, (u, v), sub(-t, xs, a), sub(q, xs, a), -S.oo, False)
    empty_basis = S.zeros(3, 0)
    ans = minimize(f, q, xs, basis=empty_basis)
    check(ans, (), 1, 0, 1, True)
    print("lattices: four cases including rank drop and dimension zero", flush=True)


def check_exhaustive():
    rng = Random(12282026)
    points = 0
    cases = 0
    # Every summand is nonnegative on the domain. The first three squares
    # bound the search intervals by the value at the always feasible origin.
    def bound(fn, centre, feasible):
        nonlocal points
        upper = fn(0, 0, 0)
        r = isqrt(upper)
        for coords in product(*(range(a-r, a+r+1) for a in centre)):
            if feasible(*coords):
                points += 1
                upper = min(upper, fn(*coords))
        return upper

    for i in range(40):
        a, b, c, e = (rng.randint(-2, 2) for _ in range(4))
        m, n, h = (rng.randint(-1, 1) for _ in range(3))
        s, d, k = rng.randint(-1, 1), rng.randint(1, 3), rng.randint(0, 1)

        def height(X, T):
            return X**2 + s*X - d*T

        def cost(X, T, V):
            return ((X-a)**2 + (T-b)**2 + (V-c)**2 + T*(m*V+n*X+h*T+e)**2
                    - k*T*height(X, T) + (m*X+V-h*T+e)**2 + int(i % 3 == 0)*T**3)

        f, q = cost(x, t, v), height(x, t)
        for eq in (False, True):
            target = bound(cost, (a, b, c),
                           lambda X, T, V: height(X, T) == 0 if eq else height(X, T) <= 0)
            result = minimize(f, q, (x, t, v), equality=eq)
            check(result, (x, t, v), f, q, target, True, eq)
            cases += 1

    for i in range(30):
        a, b, c, e = (rng.randint(-2, 2) for _ in range(4))
        m, n, h = (rng.randint(-1, 1) for _ in range(3))

        def cost(J, U, V):
            return ((J-a)**2 + (U-b)**2 + (V-c)**2 + (1+J)*(U+n*V+h*J+e)**2
                    + (m*J*U + V + n*J**2 + e)**2)

        f = cost(j, u, v)
        target = bound(cost, (a, b, c), lambda J, U, V: J >= 0)
        result = minimize_parameter(f, j, (u, v))
        check(result, (j, u, v), f, -j, target, True)
        cases += 1
    print(f"independently bounded exhaustive comparisons: {cases} minima, {points} points",
          flush=True)


def check_errors():
    cases = [
        (v**4, x**2-t, (x, t, v), {}),
        (v, t**3, (t, v), {}),
        (v, -x**2-t, (x, t, v), {}),
        (v**3, x**2+y**2-t, (x, t, y, v), {}),
        (x+0.25, x, (x,), {}),
        (x, -1, (x,), {"basis": [[3, 6]]}),
        (x, -1, (x,), {"basis": [[1.25]]}),
        (x, -1, (x, x), {}),
    ]
    for case in cases:
        try:
            minimize(*case[:3], **case[3])
        except ValueError:
            continue
        raise AssertionError(case)
    print(f"rejected unsupported inputs: {len(cases)}")


if __name__ == "__main__":
    check_param()
    check_domains()
    check_lattices()
    check_exhaustive()
    check_errors()
