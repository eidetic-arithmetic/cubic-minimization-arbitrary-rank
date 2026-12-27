"""Exact examples for binary-base.md. Run with assertions enabled."""

from fractions import Fraction as Q
from itertools import product
from math import ceil, factorial, floor


def dot(v, w):
    return sum(a * b for a, b in zip(v, w))


def times(matrix, v):
    a, b, c = matrix
    x, y = v
    return a * x + b * y, b * x + c * y


def norm(matrix, v):
    return dot(v, times(matrix, v))


def solve(matrix, v):
    a, b, c = matrix
    x, y = v
    determinant = a * c - b * b
    return Q(c * x - b * y, determinant), Q(a * y - b * x, determinant)


def sub(v, w):
    return tuple(a - b for a, b in zip(v, w))


def lattice_box(center, radius):
    return product(*(range(ceil(v - radius), floor(v + radius) + 1) for v in center))


def constant_hessian():
    matrix = Q(2, 3), Q(1, 3), Q(2, 3)
    modulus = 5
    # Make changes in the guard divisible by the height modulus as well.
    spatial_modulus = 2*modulus

    def guard(x, y):
        return Q(5*x*x + 2*x*y + 7*y*y + x - 2*y + 4, 2)

    def linear(x, y, t):
        return (Q(t*(x + 2*y + 1) + x*x - x*y + 1, modulus),
                Q(t*(2*x - y - 1) + y*y + x - 2, modulus))

    def center(x, y, t):
        return tuple(-v for v in solve(matrix, linear(x, y, t)))

    cases = strict_rounding_errors = 0
    for a, b, r in product(range(spatial_modulus), range(spatial_modulus), range(modulus)):
        # The eigenvalues are 1/3 and 1. Coordinate rounding gives cost <= 1/2,
        # so all closest lattice points lie within distance 2 of the center.
        fractional_center = tuple(v % 1 for v in center(a, b, r))
        correction, offset = min(
            (norm(matrix, sub(u, fractional_center)), u)
            for u in lattice_box(fractional_center, 2)
        )
        if correction < norm(matrix, sub(tuple(map(round, fractional_center)), fractional_center)):
            strict_rounding_errors += 1

        guard_shift = (r - guard(a, b)) % modulus
        for dx, dy, height_step in ((0, 0, 0), (-1, 1, 0), (1, -2, 2)):
            x, y = a + spatial_modulus*dx, b + spatial_modulus*dy
            endpoint = r + modulus*ceil((guard(x, y) - r) / modulus)
            assert endpoint == guard(x, y) + guard_shift
            assert endpoint - modulus < guard(x, y) <= endpoint
            t = endpoint + modulus*height_step
            assert (x % spatial_modulus, y % spatial_modulus, t % modulus) == (a, b, r)
            actual_center = center(x, y, t)
            assert tuple(v % 1 for v in actual_center) == fractional_center
            closest = tuple(floor(v) + delta for v, delta in zip(actual_center, offset))
            g = 2*t**3 + t*(x*x + 3*y*y) + x*y - 2*x + 1
            beta = linear(x, y, t)
            remainder = g - norm(matrix, actual_center)
            actual = []
            for u in lattice_box(actual_center, 2):
                raw = norm(matrix, u) + 2*dot(beta, u) + g
                assert raw == remainder + norm(matrix, sub(u, actual_center))
                actual.append(raw)
            assert min(actual) == remainder + correction
            assert norm(matrix, closest) + 2*dot(beta, closest) + g == min(actual)
            cases += 1

    assert strict_rounding_errors > 0
    return modulus*spatial_modulus**2, cases, strict_rounding_errors


def irrational_quartic(x, y):
    h = x*x - 2*y*y
    line = x + 4*y
    quadratic = Q(line*line, 4) + Q(h, 2)
    linear = Q(line, 4) - x
    return h*h + h*line + quadratic + linear + 2


def irrational_lift(x, y, slack, error):
    h = x*x - 2*y*y
    line = x + 4*y
    t, u = x*x + y*y + slack, 3*x*y + error
    raw = (t*(x*x + 4*y*y + 1) - 6*x*y*u + u*u - x*x - y*y
           + h*line + Q(line*line, 4) + Q(h, 2) + Q(line, 4) - x + 2)
    assert raw == irrational_quartic(x, y) + error**2 + slack*(x*x + 4*y*y + 1)
    return raw


def pell_tails():
    count = lifts = 0
    ray_signs = set()
    for (start_u, start_v), step in product(((5, -2), (-7, -2), (1, -2)), (-1, 1)):
        # Pull back by U = 4x+1 and V = 4y-2. The unit (3+2 sqrt(2))^2
        # acts by a matrix congruent to the identity modulo 4.
        u, v = start_u, start_v
        level = u*u - 2*v*v
        for _ in range(10):
            next_u, next_v = 17*u + 24*step*v, 12*step*u + 17*v
            assert abs(next_u) > abs(u) and abs(next_v) > abs(v)
            u, v = next_u, next_v
            assert (u % 4, v % 4) == (1, 2)
            assert u*u - 2*v*v == level
            x, y = (u - 1)//4, (v + 2)//4
            centered = Q(level + 7, 16)
            assert x*x - 2*y*y + Q(x + 4*y, 2) == centered
            assert irrational_quartic(x, y) == centered**2 + centered/2 - x + 2
            ray_signs.add((u > 0, v > 0))
            for slack, error in ((0, 0), (0, -2), (3, 1)):
                irrational_lift(x, y, slack, error)
                lifts += 1
            count += 1
        assert (u > 0) == (irrational_quartic(x, y) < 0)

    assert len(ray_signs) == 4
    return count, lifts


def polynomial_paths():
    # The top coefficient is positive for any nonzero rational leading pair.
    # Recover it by finite differences for paths of several degrees and slopes.
    count = 0
    for degree, (a, b) in product(range(1, 5), ((1, 0), (0, 1), (1, 1), (3, 2), (-7, 5), (17, -12))):
        a, b = Q(a, 3), Q(b, 3)
        values = [irrational_quartic(a*n**degree + 2*n**(degree-1) - 1,
                                     b*n**degree - n**(degree-1) + 2)
                  for n in range(4*degree + 1)]
        for _ in range(4*degree):
            values = [b - a for a, b in zip(values, values[1:])]
        assert values == [factorial(4*degree)*(a*a - 2*b*b)**2]
        assert values[0] > 0
        count += 1
    return count


def fourth_power():
    # Completion cancels the quartic and cubic. The residual quadratic is
    # positive outside -3 <= x <= 0, even before the lattice correction.
    minima = {}
    count = 0
    for x in range(-15, 16):
        linear = 4*x*x + 2*x + 1
        center = -Q(linear, 8)
        remainder = Q(x*(x + 3), 4) - Q(1, 16)
        values = []
        for y in range(floor(center) - 2, floor(center) + 3):
            raw = x**4 + x**3 + x*x + x + linear*y + 4*y*y
            assert raw == remainder + 4*(y - center)**2
            values.append(raw)
            count += 1
        minima[x] = min(values)
        assert minima[x] == remainder + 4*(round(center) - center)**2
        if x < -3 or x > 0:
            assert remainder > 0
    assert {x for x in minima if minima[x] == min(minima.values())} == {-3, -2, -1, 0}
    assert min(minima.values()) == 0
    return count


def rational_line():
    # Use s = x-2y, whose zero line is the repeated factor of the quartic.
    # The y^2 coefficient is negative on (2,3), but nonnegative on integers.
    # A linear drift on either of its two zero fibres determines escape.
    count = 0
    for s, y in product(range(-8, 9), range(-9, 10)):
        x = s + 2*y
        transverse = x - 2*y
        top = transverse**2 * (transverse**2 + y*y)
        leading = (s - 2)*(s - 3)
        assert leading >= 0
        constant = s**4 + s*s
        bounded = top + (6 - 5*transverse)*y*y + leading*y + transverse**2
        drifting = top + (6 - 5*transverse)*y*y + transverse*(transverse - 2)*y + transverse**2
        assert bounded == leading*y*(y + 1) + constant >= constant
        assert drifting == leading*y*y + s*(s - 2)*y + constant
        assert (y == 0 or y == -1 or not leading) == (bounded == constant)
        if s == 3:
            assert drifting == 90 + 3*y
        count += 1
    return count


def affine_shear():
    def semidefinite(matrix):
        a, b, c = matrix
        return a >= 0 and c >= 0 and a*c >= b*b

    height_matrix = (2, 1, 2)
    base_points = list(product(range(-3, 4), repeat=2)) + [(10**6, -(10**6)), (0, 10**9)]
    count = 0
    for (x, y), slack in product(base_points, (0, 1, 17)):
        t = x*x + y*y + slack
        matrix = (2*t + 2 + x, t + y, 2*t + 2 - x)
        affine = (x + 2*y + 1, 2*x - y - 1)
        shift = solve(height_matrix, affine)
        error = (x*x + 1, x*y + y - 1)
        base_linear = times((2 + x, y, 2 - x), shift)
        linear = tuple(t*a + b + e for a, b, e in zip(affine, base_linear, error))
        original_center = solve(matrix, tuple(-v for v in linear))
        sheared_center = solve(matrix, tuple(-v for v in error))
        assert sub(original_center, tuple(-v for v in shift)) == sheared_center

        # (t+2)I/2 <= H <= 4(t+2)I. A rounded point costs at most
        # 2(t+2) over the continuous minimum, so all minimizers lie within 2
        # of the center, which lies within 3 of the origin after the shear.
        a, b, c = matrix
        assert semidefinite((2*a - t - 2, 2*b, 2*c - t - 2))
        assert semidefinite((4*(t + 2) - a, -b, 4*(t + 2) - c))
        assert dot(sheared_center, sheared_center) < 9
        direct_min = min(norm(matrix, u) + 2*dot(linear, u)
                         for u in lattice_box(original_center, 2))
        constant = norm(matrix, shift) - 2*dot(linear, shift)
        sheared_values = []
        for u in lattice_box(tuple(-p for p in shift), 5):
            v = tuple(a + b for a, b in zip(u, shift))
            sheared_values.append(norm(matrix, v) + 2*dot(error, v) + constant)
        assert direct_min == min(sheared_values)
        x_residue, y_residue = x % 3, y % 3
        residue_affine = (x_residue + 2*y_residue + 1, 2*x_residue - y_residue - 1)
        residue_shift = solve(height_matrix, residue_affine)
        assert tuple(v % 1 for v in shift) == tuple(v % 1 for v in residue_shift)
        count += 1
    return count


if __name__ == "__main__":
    print("Full residue classes, constant-Hessian fibres, strict rounding errors", constant_hessian())
    print("Pell tail points, lifted cubic identities", pell_tails())
    print("Rational polynomial leading terms", polynomial_paths())
    print("Fourth-power identities", fourth_power())
    print("Repeated rational line identities", rational_line())
    print("Height-leading affine shears", affine_shear())
