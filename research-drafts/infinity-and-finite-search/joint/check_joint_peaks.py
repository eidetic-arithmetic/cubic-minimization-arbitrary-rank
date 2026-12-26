"""Check the rank-sixteen example and the integer tail sum."""

from bisect import bisect_left, bisect_right
from itertools import product
from math import exp, floor, gamma, isclose, log, log1p, pi, prod, sqrt

UNIT = {2: (1, 1, 1), 3: (4, 3, 2), 5: (41, 24, 14)}
IDENTITY = (1, 0, 0)
SCALE = 1 << 160


def norm(d, coefficients):
    x, y, z = coefficients
    return x**3 + d*y**3 + d*d*z**3 - 3*d*x*y*z


def multiply(d, left, right):
    a, b, c = left
    x, y, z = right
    return (
        a*x + d*(b*z + c*y),
        a*y + b*x + d*c*z,
        a*z + b*y + c*x,
    )


def powers(d, unit, limit):
    result = [IDENTITY]
    for _ in range(limit):
        result.append(multiply(d, result[-1], unit))
    return result


def floor_scaled_cube_root(d):
    lower, upper = SCALE, d*SCALE
    target = d*SCALE**3
    while upper - lower > 1:
        middle = (lower + upper) // 2
        if middle**3 <= target:
            lower = middle
        else:
            upper = middle
    return lower


def evaluation_interval(coefficients, root):
    """Integer endpoints for SCALE**2 times the real value."""
    x, y, z = coefficients
    return (
        x*SCALE**2 + y*SCALE*root + z*root**2,
        x*SCALE**2 + y*SCALE*(root + 1) + z*(root + 1)**2,
    )


def strictly_less(left, right):
    """Certify a comparison of two disjoint integer intervals."""
    if left[1] < right[0]:
        return True
    assert right[1] < left[0], (left, right)
    return False


def check_generators(roots):
    for d, unit in UNIT.items():
        _, unit_upper = evaluation_interval(unit, roots[d])
        for j, bound in enumerate(unit):
            monomial_lower = roots[d]**j * SCALE**(2-j)
            assert unit_upper + 2*SCALE**2 < 3*(bound + 1)*monomial_lower
        solutions = [
            triple
            for triple in product(*(range(bound + 1) for bound in unit))
            if norm(d, triple) == 1
        ]
        assert solutions == [IDENTITY, unit], (d, solutions)

    # In the type-25 order the coefficient of cubert(5) is a multiple of five.
    powers_of_five_unit = powers(5, UNIT[5], 5)
    for exponent, (_, linear, _) in enumerate(powers_of_five_unit):
        assert linear % 5 == (4*exponent) % 5
    constant, linear, quadratic = powers_of_five_unit[5]
    assert norm(25, (constant, quadratic, linear//5)) == 1


def leading_multiplicity(anchor, comparator, decrease):
    if strictly_less((2*comparator[0], 2*comparator[1]), anchor):
        return 0
    if strictly_less((2*anchor[0], 2*anchor[1]), comparator):
        return 0
    left, right = sorted((anchor, comparator))
    difference = (right[0] - left[1], right[1] - left[0])
    assert difference[0] > 0
    for j, power_interval in enumerate(decrease):
        if strictly_less(power_interval, difference):
            return j
    raise AssertionError("no failed leading threshold in the generated powers")


def actual_options(anchor_values, comparator_values, n):
    x = anchor_values[n]
    options = []
    for h in range(bisect_left(comparator_values, (x + 1)//2),
                   bisect_right(comparator_values, 2*x)):
        y = comparator_values[h]
        choices = bisect_right(anchor_values, x) - bisect_left(anchor_values, abs(x-y))
        if choices:
            options.append((h, choices))
    return options


def check_late_layers(powers_by_field, exact_values, roots, last_n):
    real_units = {
        d: sum(coefficient*d**(j/3) for j, coefficient in enumerate(unit))
        for d, unit in UNIT.items()
    }
    constant_terms = {
        d: [triple[0] for triple in values] for d, values in powers_by_field.items()
    }
    simultaneous_layers = 0
    comparator_delays = [0, 0]
    sole_latest = [0, 0]
    all_layers = {}
    for n in range(8, last_n + 1):
        anchor = exact_values[2][n]
        x = constant_terms[2][n]
        counts = []
        comparator_heights = []
        for d in (3, 5):
            # The floating estimate selects a candidate. The inequalities
            # below certify that it is the unique nearest integer in log scale.
            h = floor(n*log(real_units[2])/log(real_units[d]) + 0.5)
            y_reals = exact_values[d][h]
            generator = evaluation_interval(UNIT[d], roots[d])
            assert y_reals[1]**2 * SCALE**2 < anchor[0]**2 * generator[0]
            assert anchor[1]**2 * SCALE**2 < y_reals[0]**2 * generator[0]

            count = leading_multiplicity(anchor, y_reals, exact_values[2][n::-1])
            options = actual_options(constant_terms[2], constant_terms[d], n)
            assert options == ([(h, count)] if count else []), (d, n, h, count, options)

            y = constant_terms[d][h]
            assert max(powers_by_field[d][h]) == y
            counts.append(count)
            comparator_heights.append(y)

        final_height = max(x, *comparator_heights)
        if all(counts):
            simultaneous_layers += 1
            for i, height in enumerate(comparator_heights):
                if height > x:
                    comparator_delays[i] += 1
                if height > max(x, comparator_heights[1-i]):
                    sole_latest[i] += 1
            assert final_height < constant_terms[2][n+1]
            assert max(powers_by_field[2][n]) == x
        all_layers[n] = (final_height, (x + 1)*prod(counts))
    assert simultaneous_layers > 10
    assert all(comparator_delays)
    assert all(sole_latest)
    return all_layers, simultaneous_layers, sole_latest


def exact_box_count(radius, powers_by_field):
    visible = {
        d: [coordinates[0] for coordinates in values if max(coordinates) <= radius]
        for d, values in powers_by_field.items()
    }
    total = 0
    for x in visible[2]:
        upper_copy = bisect_right(visible[2], x)
        per_comparator = [
            sum(
                upper_copy - bisect_left(visible[2], abs(x-y))
                for y in visible[d][bisect_left(visible[d], (x+1)//2):bisect_right(visible[d], 2*x)]
            )
            for d in (3, 5)
        ]
        total += (x + 1)*prod(per_comparator)
    return total


def check_radius_formula(powers_by_field, layers, last_n):
    integer_boxes = range(1, 96)
    for radius in integer_boxes:
        visible = {
            d: [triple for triple in values if max(triple) <= radius]
            for d, values in powers_by_field.items()
        }
        literal = sum(
            x + 1
            for anchor, first, second, copy_one, copy_two in product(
                visible[2], visible[3], visible[5], visible[2], visible[2]
            )
            for x, y, w, z, t in [(anchor[0], first[0], second[0], copy_one[0], copy_two[0])]
            if 2*y >= x and 2*w >= x and abs(x-y) <= z <= x and abs(x-w) <= t <= x
        )
        assert exact_box_count(radius, powers_by_field) == literal

    first_x = powers_by_field[2][8][0]
    past = exact_box_count(first_x - 1, powers_by_field)
    for n in range(8, last_n + 1):
        h, contribution = layers[n]
        x_next = powers_by_field[2][n+1][0]
        if contribution:
            assert exact_box_count(h-1, powers_by_field) == past
            assert exact_box_count(h, powers_by_field) == past + contribution
        else:
            assert exact_box_count(x_next-1, powers_by_field) == past
        past += contribution


def scaled_tail_sum(a, left_power, right_power, s_numerator, s_denominator):
    """The sum in (10) with A_0=0 and its common exponential removed."""
    total_power = left_power + right_power
    exact_threshold = (left_power*s_numerator)**left_power * (
        right_power*s_numerator)**right_power
    denominator_power = s_denominator**total_power
    s = s_numerator/s_denominator
    first_sum = total_power*s_numerator//s_denominator + 1
    total = 0.0
    for current_sum in range(first_sum, first_sum + 28):
        layer = 0.0
        for first in range(1, current_sum):
            second = current_sum - first
            power_product = first**left_power * second**right_power * denominator_power
            if power_product > exact_threshold:
                layer += log1p((power_product-exact_threshold)/exact_threshold)
        total += exp(-a*(current_sum-total_power*s))*layer
    return total


def scaled_tail_asymptotic(a, left_power, right_power, s):
    total_power = left_power + right_power
    delta = floor(total_power*s) + 1 - total_power*s
    periodic = sum(exp(-a*(delta+j))*(delta+j)**1.5 for j in range(28))
    return sqrt(left_power*right_power/total_power)*sqrt(2*pi)/gamma(2.5)*periodic/sqrt(s)


def check_tail():
    a = log(sum(c*2**(j/3) for j, c in enumerate(UNIT[2])))
    errors = []
    for left_power, right_power in ((1, 1), (2, 1)):
        for offset in range(4):
            numerator = 4*300 + offset
            exact = scaled_tail_sum(a, left_power, right_power, numerator, 4)
            expected = scaled_tail_asymptotic(a, left_power, right_power, numerator/4)
            assert isclose(exact, expected, rel_tol=0.015), (left_power, offset, exact, expected)
            errors.append(abs(exact/expected - 1))
    return max(errors)


def main():
    last_n = 512
    roots = {d: floor_scaled_cube_root(d) for d in UNIT}
    check_generators(roots)
    powers_by_field = {d: powers(d, unit, last_n+2) for d, unit in UNIT.items()}
    exact_values = {
        d: [evaluation_interval(triple, roots[d]) for triple in values]
        for d, values in powers_by_field.items()
    }
    layers, simultaneous, latest = check_late_layers(powers_by_field, exact_values, roots, last_n)
    check_radius_formula(powers_by_field, layers, last_n)
    tail_error = check_tail()
    print("Verified the type-2/3/5 generators, the type-25 index, and both gates on layers 8–512.")
    print(f"{simultaneous} simultaneous layers, with the 3/5 comparator uniquely last {latest}.")
    print("Compared literal boxes at integer radii 1–95 and checked every late integer jump.")
    print(f"Maximum relative error in the numerical tail checks: {tail_error:.4%}.")


if __name__ == "__main__":
    main()
