from itertools import product


def _product_threshold(linear, quadratic, target):
    width = abs(target)
    if -width <= linear <= width:
        return linear * quadratic <= target
    cutoff = int(target < 0)
    if linear > width:
        return quadratic <= -cutoff
    return quadratic >= cutoff


def _determinant_3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g)


def reducible_level_checks():
    product_tests = 0
    for linear, quadratic, target in product(
        range(-20, 21), range(-10, 11), range(-18, 19)
    ):
        if _product_threshold(linear, quadratic, target) != (linear * quadratic <= target):
            raise ValueError("shifted product tail or zero fiber mismatch")
        product_tests += 1

    native_tests = 0
    accepting = []
    for coords in product(range(4), repeat=5):
        squared_norm = sum(x*x for x in coords)
        for t in range(8):
            linear = 2*t + 1
            quadratic = t*t + squared_norm - 5
            if _product_threshold(linear, quadratic, -12):
                accepting.append((coords, t))
            native_tests += 1
    if accepting != [((0, 0, 0, 0, 0), 1)]:
        raise ValueError("shifted six-coordinate native minimizer mismatch")

    norm_tests = 0
    for x, y, z in product(range(-5, 6), repeat=3):
        # Columns are the images of 1, theta, theta^2 under
        # multiplication by x+y*theta+z*theta^2, where theta^3=2.
        matrix = ((x, 2*z, 2*y), (y, x, 2*z), (z, y, x))
        if _determinant_3(matrix) != x**3 + 2*y**3 + 4*z**3 - 6*x*y*z:
            raise ValueError("cubic norm reading mismatch")
        norm_tests += 1

    return {"factor_tail_tests": product_tests, "six_coordinate_points": native_tests,
            "native_minimum": -9, "native_minimizer": [0, 0, 0, 0, 0, 1],
            "cubic_norm_determinants": norm_tests}


if __name__ == "__main__":
    print(reducible_level_checks())
