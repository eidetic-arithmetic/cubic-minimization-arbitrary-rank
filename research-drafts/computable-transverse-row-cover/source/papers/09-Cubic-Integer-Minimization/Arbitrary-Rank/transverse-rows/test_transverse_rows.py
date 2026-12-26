from fractions import Fraction
from itertools import islice, product
from math import factorial
import unittest

from transverse_rows import AlgebraicRay, DyadicBound, ceil_log2


class TransverseRowsTest(unittest.TestCase):
    def ray(self, root: int = 1) -> AlgebraicRay:
        return AlgebraicRay.from_power_basis(
            [-2, 0, 1], root, [[0], [1], [0, 1], [0, 2]], [[0], [0], [0], [0]]
        )

    def test_real_embedding_and_projection(self):
        positive = self.ray().cover("1/2")
        negative = self.ray(0).cover("1/2")
        coordinate = positive.ray.project_grid((1000, 2, 3, 900))
        self.assertEqual(positive.ray.indices, (1, 2))
        self.assertEqual(coordinate, (2, 3))
        self.assertTrue(positive.triggers(coordinate, 1))
        self.assertFalse(negative.triggers(coordinate, 1))
        v, b = positive.find_row(coordinate, 1)
        self.assertTrue(positive.contains((v, b)))
        self.assertEqual(sum(x * y for x, y in zip(v, coordinate)), b)
        self.assertEqual(positive.budget, negative.budget)
        self.assertIsNone(negative.find_row(coordinate, 1))

    def test_exact_trigger_equality_and_integer_scaling(self):
        ray = AlgebraicRay.from_power_basis([-2, 0, 1], 1, [[1], [0, 1]], [[0], [0, -1]])
        cover = ray.cover("2/3")
        self.assertTrue(cover.triggers((1, 1), 1))
        self.assertFalse(cover.triggers((2, 2), 2))
        # A zero pivot remains an exact zero product with a positive denominator.
        self.assertTrue(cover.triggers((0, 17), 7))
        self.assertEqual(cover.find_row((0, 17), 7), ((1, 0), 0))
        self.assertFalse(cover.contains(((0, 0), 1)))
        with self.assertRaises(ValueError):
            cover.triggers((1, 1), Fraction(3, 2))
        with self.assertRaises(ValueError):
            cover.find_row((1, 1), 0)

    def test_nongalois_budget_uses_all_infinite_places(self):
        ray = AlgebraicRay.from_power_basis(
            [-2, 0, 0, 1], 0, [[0, 0, 0, 1], [0, 1], [0, 0, 1]],
            [[0], ["1/7", "2/5"], ["-3/11"]],
        )
        cover = ray.cover("2/7")
        budget = cover.budget
        self.assertEqual(ray.indices, (0, 1, 2))
        self.assertEqual(budget.field_degree, 3)
        self.assertEqual(budget.closure_degree_bound, factorial(3))
        self.assertEqual(budget.form_count, 4 * factorial(3))
        self.assertEqual(budget.aac_parameter, 3)
        # Tracked from the exact denominator/house budget for (T/2,T^2/2,1/7+2T/5,-3/11).
        self.assertEqual(budget.frame_log_height_bound, ceil_log2(770 * 5))
        self.assertEqual(budget.discriminant_log_bound, 6 * 5 * ceil_log2(2 * 3 * 15 * 3))
        s, R, D, parameter = 4, 24, 6, 3
        expected_exponent = ((16 * (s + R + 1)) ** (3 * s + 70) * (D + 1) ** 7
                             * (parameter + 1) ** 6
                             * (((D + 1) * (parameter + 1)).bit_length()) ** 7)
        self.assertEqual(budget.aac_exponent, expected_exponent)
        self.assertEqual(budget.row_bound.shift,
                         expected_exponent + ceil_log2(2 * budget.aac_threshold_factor))
        self.assertLessEqual(ceil_log2(budget.trace_log2_bound), budget.row_bound.shift)

    def test_symbolic_bound_and_lazy_exact_row_family(self):
        self.assertTrue(DyadicBound(3, 4).contains(2 ** 48))
        self.assertFalse(DyadicBound(3, 4).contains(2 ** 48 + 1))
        self.assertTrue(DyadicBound(3, 4).contains(-(2 ** 48)))
        cover = self.ray().cover(1)
        expected = {(v, b) for *v_list, b in product(range(-1, 2), repeat=3)
                    if any(v := tuple(v_list))}
        rows = list(islice(cover.rows(), len(expected)))
        self.assertEqual(set(rows), expected)
        self.assertEqual(len(set(rows)), len(rows))
        self.assertTrue(all(cover.contains(row) for row in rows))
        self.assertTrue(cover.budget.row_bound.contains(1 << 60000))

    def test_cutoff_uses_epsilon_and_the_additional_denominator_saving(self):
        cutoff = self.ray().cutoff(2, "1/10")
        self.assertEqual(cutoff.cover.saving, Fraction(1, 41))
        self.assertEqual(cutoff.denominator_exponent, Fraction(31, 10))
        self.assertEqual(cutoff.width_exponent, Fraction(41, 40))
        self.assertEqual(cutoff.constant.shift, cutoff.cover.budget.row_bound.shift)
        self.assertGreaterEqual(cutoff.constant.factor, 2)
        for beta, epsilon in [("101/100", "1/1000"), (5, "1/3"), (20, 2)]:
            cutoff = self.ray().cutoff(beta, epsilon)
            margin = Fraction(beta) - 1
            self.assertGreaterEqual(cutoff.denominator_exponent, 3 / margin)
            self.assertLessEqual(cutoff.denominator_exponent, 3 / margin + Fraction(epsilon))
            self.assertLessEqual(cutoff.width_exponent, 1 / margin + Fraction(epsilon))
        with self.assertRaises(ValueError):
            self.ray().cutoff(1, "1/10")

    def test_reject_invalid_field_or_direction(self):
        with self.assertRaises(ValueError):
            AlgebraicRay.from_power_basis([-4, 0, 1], 0, [[1], [0, 1]], [[0], [0]])
        with self.assertRaises(ValueError):
            AlgebraicRay.from_power_basis([1, 0, 1], 0, [[1], [0, 1]], [[0], [0]])
        with self.assertRaises(ValueError):
            AlgebraicRay.from_power_basis([-2, 0, 1], 0, [[1], [2]], [[0], [0]])
        with self.assertRaises(TypeError):
            self.ray().cover(0.5)


if __name__ == "__main__":
    unittest.main()
