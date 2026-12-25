"""Exact fixtures for shared-field trace merging and exponent-gap compression."""
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product


ZERO = (0, 0, 0)
ONE = (1, 0, 0)
UNIT = (1, 1, 1)


def add(left, right):
    return tuple(a + b for a, b in zip(left, right))


def scale(left, factor):
    return tuple(a * factor for a in left)


def mul(left, right):
    out = [0, 0, 0]
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            exponent = i + j
            out[exponent % 3] += a * b * (2 if exponent >= 3 else 1)
    return tuple(out)


@lru_cache(None)
def unit_power(n):
    if n == 0:
        return ONE
    square = mul(unit_power(n // 2), unit_power(n // 2))
    return mul(square, UNIT) if n % 2 else square


@lru_cache(None)
def real_sign(value):
    if value == ZERO:
        return 0
    low, high = Fraction(1), Fraction(2)
    while True:
        if sum(a * (low if a >= 0 else high) ** i for i, a in enumerate(value)) > 0:
            return 1
        if sum(a * (high if a >= 0 else low) ** i for i, a in enumerate(value)) < 0:
            return -1
        mid = (low + high) / 2
        if mid ** 3 < 2:
            low = mid
        else:
            high = mid


def bound(value):
    return sum(abs(a) * 2 ** i for i, a in enumerate(value))


def trace_sign(coefficients, times):
    value = sum(3 * mul(a, unit_power(n))[0] for a, n in zip(coefficients, times))
    return (value > 0) - (value < 0)


def make_tree(coefficients):
    active, *rest = coefficients
    if not rest:
        trace = active[0]
        return ("end", (trace > 0) - (trace < 0)), 0
    if active == ZERO:
        child, cap = make_tree(rest)
        return ("skip", child), cap
    sign = real_sign(active)
    upper = 2 * bound(active) + 3 * sum(map(bound, rest))
    cap = 0
    while real_sign(add(scale(mul(active, unit_power(cap)), sign), (-upper, 0, 0))) <= 0:
        cap += 1
    children = []
    all_caps = [cap]
    for gap in range(cap + 1):
        combined = add(mul(active, unit_power(gap)), rest[0])
        child, child_cap = make_tree([combined] + rest[1:])
        children.append(child)
        all_caps.append(child_cap)
    return ("node", sign, tuple(children)), max(all_caps)


def predict(tree, gaps):
    kind, *data = tree
    if kind == "end":
        return data[0]
    if kind == "skip":
        return predict(data[0], gaps[1:])
    sign, children = data
    gap = gaps[0]
    return sign if gap >= len(children) else predict(children[gap], gaps[1:])


def times_from(gaps):
    return tuple(sum(gaps[i:]) for i in range(len(gaps))) + (0,)


def run_many_clock_checks():
    rows = [
        (ONE, scale(UNIT, -1), ONE, (-3, 0, 0)),
        (ZERO, (2, -2, 1), (-3, 2, -1), ONE),
        (ZERO, ZERO, ZERO, ZERO),
    ]
    period = 1
    while tuple(x % 7 for x in unit_power(period)) != ONE:
        period += 1
    tested = 0
    for indices in permutations(range(3)):
        for row in rows:
            coefficients = tuple(row[i] for i in indices) + (row[-1],)
            tree, cap = make_tree(coefficients)
            probes = sorted({0, 1, 2, cap, cap + 1, cap + period + 2, 119})
            for gaps in product(probes, repeat=3):
                compressed = tuple(
                    g if g <= cap else cap + 1 + (g - cap - 1) % period
                    for g in gaps
                )
                times, bounded = times_from(gaps), times_from(compressed)
                observed = trace_sign(coefficients, times)
                if not (predict(tree, gaps) == observed == trace_sign(coefficients, bounded)):
                    raise ValueError("shared-field trace sign was lost")
                if any((a - b) % period for a, b in zip(times, bounded)):
                    raise ValueError("exponent gap compression lost a unit residue")
                if max(bounded) > 3 * (cap + period):
                    raise ValueError("explicit compression bound failed")
                tested += 1
    # A leading two-block cancellation survives arbitrarily large positive time.
    for base in (1, 7, 30, 103):
        if trace_sign((ONE, scale(UNIT, -1)), (base + 1, base)) != 0:
            raise ValueError("common-wall equality was lost")
    return tested


if __name__ == "__main__":
    print(run_many_clock_checks())
