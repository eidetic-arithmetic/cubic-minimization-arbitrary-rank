"""Exact certificates for the transverse grid cover and the shifted-point cutoff."""

from dataclasses import dataclass
from fractions import Fraction
from math import ceil, comb, factorial, gcd, lcm
from typing import Iterator, Sequence

from sympy import Matrix, Poly, QQ, Symbol


Scalar = int | str | Fraction
Coefficients = Sequence[Scalar]
Row = tuple[tuple[int, ...], int]
T = Symbol("T")


def _rational(value: Scalar) -> Fraction:
    if type(value) not in (int, str, Fraction):
        raise TypeError("expected an integer, a rational string, or a Fraction")
    return Fraction(value)


def _poly(coefficients: Coefficients) -> Poly:
    return Poly.from_list([_rational(c) for c in reversed(coefficients)], T, domain=QQ)


def ceil_log2(value: int) -> int:
    if value < 1:
        raise ValueError("expected a positive integer")
    return (value - 1).bit_length()


def _coefficient_denominator(polynomials: Sequence[Poly]) -> int:
    return lcm(*(int(c.q) for p in polynomials for c in p.all_coeffs()))


def _house_bound(polynomials: Sequence[Poly], root_bound: int) -> int:
    """Integer upper bound on absolute values at every embedding."""
    return max(1, *(ceil(sum(abs(Fraction(c)) * root_bound ** j
                             for j, c in enumerate(reversed(p.all_coeffs()))))
                    for p in polynomials))


def _aac_exponent(dimension: int, forms: int, degree: int, parameter: int) -> int:
    """The exponent of 2 in EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound."""
    degree_factor, saving_factor = degree + 1, parameter + 1
    log_factor = (degree_factor * saving_factor).bit_length()
    return (16 * (dimension + forms + 1)) ** (3 * dimension + 70) * (
        degree_factor ** 7 * saving_factor ** 6 * log_factor ** 7
    )


@dataclass(frozen=True)
class DyadicBound:
    """The positive integer 2^(factor * 2^shift), stored without expansion."""

    factor: int
    shift: int

    def __post_init__(self) -> None:
        if self.factor < 1 or self.shift < 0:
            raise ValueError("expected a positive factor and a nonnegative shift")

    def __str__(self) -> str:
        return f"2^({self.factor} * 2^{self.shift})"

    def contains(self, integer: int) -> bool:
        """Test |integer| <= this bound using the bit length of the input."""
        bits = ceil_log2(max(1, abs(integer)))
        return bits == 0 or ((bits - 1) // self.factor).bit_length() <= self.shift


@dataclass(frozen=True)
class RowBudget:
    field_degree: int
    closure_degree_bound: int
    form_count: int
    frame_log_height_bound: int
    discriminant_log_bound: int
    aac_parameter: int
    aac_exponent: int
    aac_threshold_factor: int
    output_log_height_bound: int
    trace_log2_bound: int
    row_bound: DyadicBound


@dataclass(frozen=True)
class AlgebraicRay:
    """The projected algebraic ray and shift in a common rational power basis."""

    modulus: Poly
    root_interval: tuple
    indices: tuple[int, ...]
    ambient_dimension: int
    direction: tuple[Poly, ...]
    shift: tuple[Poly, ...]
    ratios: tuple[Poly, ...]
    shifted_ratios: tuple[Poly, ...]
    root_bound: int

    @classmethod
    def from_power_basis(
        cls,
        minimal_polynomial: Coefficients,
        root_index: int,
        direction: Sequence[Coefficients],
        shift: Sequence[Coefficients],
    ) -> "AlgebraicRay":
        """Use ascending coefficients and a zero-based index among real roots."""
        if len(direction) != len(shift) or len(direction) < 2:
            raise ValueError("direction and shift must have the same dimension, at least two")
        polynomial = _poly(minimal_polynomial)
        degree = polynomial.degree()
        if degree < 2 or not polynomial.is_monic or any(c.q != 1 for c in polynomial.all_coeffs()):
            raise ValueError("expected a monic integral polynomial of degree at least two")
        if not polynomial.is_irreducible:
            raise ValueError("the defining polynomial must be irreducible over Q")
        roots = polynomial.intervals(sqf=True)
        if type(root_index) is not int or not 0 <= root_index < len(roots):
            raise ValueError("root index must select a real root of the defining polynomial")
        d = tuple(_poly(c).rem(polynomial) for c in direction)
        a = tuple(_poly(c).rem(polynomial) for c in shift)
        matrix = Matrix([[p.nth(j) for p in d] for j in range(degree)])
        _, indices = matrix.rref()
        if len(indices) < 2:
            raise ValueError("the ray coordinates must have rational rank at least two")
        d = tuple(d[i] for i in indices)
        a = tuple(a[i] for i in indices)
        inverse = d[0].invert(polynomial)
        u = tuple((entry * inverse).rem(polynomial) for entry in d[1:])
        w = tuple((entry - ratio * a[0]).rem(polynomial) for entry, ratio in zip(a[1:], u))
        root_bound = 1 + max(abs(int(c)) for c in polynomial.all_coeffs()[1:])
        return cls(polynomial, roots[root_index], indices, len(direction), d, a, u, w, root_bound)

    @property
    def rank(self) -> int:
        return len(self.indices)

    def project_grid(self, coordinates: Sequence[int]) -> tuple[int, ...]:
        if len(coordinates) != self.ambient_dimension or any(type(z) is not int for z in coordinates):
            raise ValueError("expected one integer grid coordinate per original coordinate")
        return tuple(coordinates[i] for i in self.indices)

    def cover(self, saving: Scalar) -> "TransverseCover":
        """Compile the cover for the requested small-product exponent."""
        delta = _rational(saving)
        if delta <= 0:
            raise ValueError("the saving must be positive")
        t = max(0, ceil(1 / delta) - 1)

        degree = self.modulus.degree()
        closure_degree = factorial(degree)
        dimension = self.rank + 1
        form_count = dimension * closure_degree
        coefficients = self.ratios + self.shifted_ratios
        height_bound = ceil_log2(_coefficient_denominator(coefficients)
                                 * _house_bound(coefficients, self.root_bound))
        # Integral primitive element by avoiding the equal-value hyperplanes of pairs of embeddings.
        primitive_bound = degree * comb(closure_degree, 2) * self.root_bound
        disc_bound = closure_degree * (closure_degree - 1) * ceil_log2(2 * primitive_bound)

        exponent = _aac_exponent(dimension, form_count, closure_degree, t)
        factor = 1 + height_bound + disc_bound
        output_height = 4 ** dimension * (dimension + 1) ** 2 * (1 + height_bound)
        trace_bound = ceil_log2(closure_degree) + 2 * (dimension + 1) * closure_degree * output_height
        row_shift = max(exponent + ceil_log2(2 * factor), ceil_log2(trace_bound))
        budget = RowBudget(degree, closure_degree, form_count, height_bound, disc_bound,
                           t, exponent, factor, output_height, trace_bound,
                           DyadicBound(1, row_shift))
        return TransverseCover(self, delta, budget)

    def cutoff(self, beta: Scalar, epsilon: Scalar) -> "TubeCutoff":
        """Compile C, p, t with q <= C * h^p * B^t under the tube hypotheses."""
        beta, epsilon = _rational(beta), _rational(epsilon)
        n = self.rank - 1
        margin = beta * n - 1
        if margin <= 0 or epsilon <= 0:
            raise ValueError("expected beta*(rank-1) > 1 and a positive tolerance")
        permitted = min(Fraction(1), margin / 2,
                        epsilon * margin ** 2 / (margin + n + 2 + epsilon * margin),
                        epsilon * margin ** 2 / (n + epsilon * margin))
        saving = Fraction(1, ceil(1 / permitted))
        cover = self.cover(saving)
        remainder = margin - saving
        coordinate_bound = _house_bound(self.direction + self.shift + self.ratios, self.root_bound)
        ray_denominator = _coefficient_denominator(self.direction)
        # Each normalization term is bounded by (1+rD) * K * denom^m * (rDK)^(m-1).
        degree = cover.budget.field_degree
        rD = self.rank * coordinate_bound
        twice_normalization_factor = 2 * (rD + 1) * ray_denominator ** degree * (
            rD ** (degree - 1)
        )
        trigger_exponent = 2 * ceil_log2(3 * coordinate_bound) + n * ceil_log2(1 + coordinate_bound)
        constant_power = max(degree + ceil_log2(twice_normalization_factor),
                             ceil(trigger_exponent / remainder))
        constant = DyadicBound(constant_power, cover.budget.row_bound.shift)
        return TubeCutoff(cover, constant, (n + 2 + saving) / remainder, Fraction(n) / remainder)

    def _sign_at_root(self, polynomial: Poly) -> int:
        """Sign in the chosen real embedding by exact interval refinement."""
        if polynomial.is_zero:
            return 0
        left, right = self.root_interval
        if left == right:
            value = polynomial.eval(left)
            return 1 if value > 0 else (-1 if value < 0 else 0)
        # The nonzero reduced polynomial is coprime to the irreducible modulus.
        while True:
            lower = upper = 0
            for coefficient in polynomial.all_coeffs():
                endpoints = (left * lower, left * upper, right * lower, right * upper)
                lower = min(endpoints) + coefficient
                upper = max(endpoints) + coefficient
            if lower > 0:
                return 1
            if upper < 0:
                return -1
            left, right = self.modulus.refine_root(left, right, steps=4, check_sqf=True)


def _modular_power(polynomial: Poly, exponent: int, modulus: Poly) -> Poly:
    result = Poly(1, T, domain=QQ)
    while exponent:
        if exponent & 1:
            result = (result * polynomial).rem(modulus)
        exponent >>= 1
        if exponent:
            polynomial = (polynomial * polynomial).rem(modulus)
    return result


def _box_shell(radius: int, dimension: int) -> Iterator[tuple[int, ...]]:
    """Visit all vectors on one max-norm shell, with the first maximal index as pivot."""
    for pivot in range(dimension):
        limits = [radius - (index < pivot) for index in range(dimension)]
        for sign in (-1, 1):
            low = [-value for value in limits]
            high = limits[:]
            low[pivot] = high[pivot] = sign * radius
            current = low[:]
            while True:
                yield tuple(current)
                index = dimension - 1
                while index >= 0 and current[index] == high[index]:
                    current[index] = low[index]
                    index -= 1
                if index < 0:
                    break
                current[index] += 1


@dataclass(frozen=True)
class TransverseCover:
    ray: AlgebraicRay
    saving: Fraction
    budget: RowBudget

    def _grid(self, coordinates: Sequence[int], denominator: int) -> tuple[int, ...]:
        if (len(coordinates) != self.ray.rank or any(type(z) is not int for z in coordinates)
                or type(denominator) is not int or denominator < 1):
            raise ValueError("expected projected integer coordinates and a positive integer denominator")
        return tuple(coordinates)

    def contains(self, row: Row) -> bool:
        """Check whether (v, b) is in the fixed transverse family v dot z = b h."""
        v, b = row
        return (len(v) == self.ray.rank and any(v)
                and all(type(c) is int and self.budget.row_bound.contains(c) for c in (*v, b)))

    def rows(self) -> Iterator[Row]:
        """Enumerate the finite family in increasing max norm, allocating no box."""
        radius = 1
        while self.budget.row_bound.contains(radius):
            for vector in _box_shell(radius, self.ray.rank + 1):
                if any(vector[:-1]):
                    yield vector[:-1], vector[-1]
            radius += 1

    def triggers(self, coordinates: Sequence[int], denominator: int) -> bool:
        """Decide the product test at the minimum possible M in the chosen embedding."""
        z = self._grid(coordinates, denominator)
        modulus = self.ray.modulus
        product = Poly(z[0] * denominator, T, domain=QQ)
        for zi, u, w in zip(z[1:], self.ray.ratios, self.ray.shifted_ratios):
            product = (product * (zi - u * z[0] - w * denominator)).rem(modulus)
        size = max(denominator, *(abs(c) for c in z))
        # Squaring removes all absolute values. Raise to the denominator of the saving.
        test = (_modular_power(product, 2 * self.saving.denominator, modulus)
                * size ** (2 * self.saving.numerator) - 1)
        return self.ray._sign_at_root(test) <= 0

    def find_row(self, coordinates: Sequence[int], denominator: int) -> Row | None:
        """Return a covering row on the trigger locus, or None outside it."""
        z = self._grid(coordinates, denominator)
        if not self.triggers(z, denominator):
            return None
        for i, zi in enumerate(z):
            common = gcd(zi, denominator)
            row = (tuple(denominator // common if j == i else 0 for j in range(len(z))),
                   zi // common)
            if self.contains(row):
                return row
        for v, b in self.rows():
            if sum(vi * zi for vi, zi in zip(v, z)) == b * denominator:
                return v, b
        raise ArithmeticError("the exact product test passed but no covering row was found")


@dataclass(frozen=True)
class TubeCutoff:
    cover: TransverseCover
    constant: DyadicBound
    denominator_exponent: Fraction
    width_exponent: Fraction
