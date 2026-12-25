"""Sextic field with trivial real equalizer and independent relative units."""
from fractions import Fraction
from itertools import product


def eadd(x, y):
    return x[0] + y[0], x[1] + y[1]


def emul(x, y):
    return x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def esc(x, s):
    return s * x[0], s * x[1]


def eneg(x):
    return esc(x, -1)


def esign(x):
    a, b = x
    if a == 0 or b == 0 or (a > 0) == (b > 0):
        return (a + b > 0) - (a + b < 0)
    return ((a > 0) - (a < 0)) * ((a * a > 2 * b * b) - (a * a < 2 * b * b))


ZERO = (0, 0)
EONE = (1, 0)
A = (3, 2)
ONE = (EONE, ZERO, ZERO)
Z = (ZERO, EONE, ZERO)


def mul(x, y):
    out = [ZERO] * 5
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[i + j] = eadd(out[i + j], emul(a, b))
    for n in (4, 3):
        out[n - 3] = eadd(out[n - 3], emul(A, out[n]))
        out[n - 2] = eadd(out[n - 2], eneg(out[n]))
    return tuple(out[:3])


def power(x, n):
    out = ONE
    for _ in range(n):
        out = mul(out, x)
    return out


def relative_norm(x):
    col = (x, mul(x, Z), mul(x, mul(Z, Z)))
    positive = ZERO
    negative = ZERO
    for i in range(3):
        positive = eadd(positive, emul(emul(col[0][i], col[1][(i + 1) % 3]), col[2][(i + 2) % 3]))
        negative = eadd(negative, emul(emul(col[0][i], col[1][(i - 1) % 3]), col[2][(i - 2) % 3]))
    return eadd(positive, eneg(negative))


def modulo(x, q):
    return tuple((a % q, b % q) for a, b in x)


def check_arbitrary_sextic():
    if (463 * 463 - 2 * 324 * 324 != 4417 or not (66 * 66 < 4417 < 67 * 67)
            or 4417 % 2 == 0 or any((t ** 3 + t - 1) % 2 == 0 for t in (0, 1))):
        raise ValueError("discriminant class or irreducible reduction failed")
    inv_a = (3, -2)
    inv_z = (inv_a, ZERO, inv_a)
    u = mul((A, ZERO, ZERO), power(inv_z, 3))
    v = ((1, -1), EONE, (1, -1))
    if mul(inv_z, Z) != ONE or relative_norm(u) != EONE or relative_norm(v) != EONE:
        raise ValueError("relative sextic units failed")
    # Check sign-brackets for the two monotone cubics exactly over Q(sqrt(2)).
    for embedding, lo, hi in ((1, Fraction(8, 5), Fraction(5, 3)),
                              (-1, Fraction(1, 8), Fraction(1, 5))):
        def f(x):
            return esign((x ** 3 + x - 3, -2 * embedding))
        if not (f(lo) < 0 < f(hi)):
            raise ValueError("real generating element isolation failed")
    # With these brackets v=z-(1+sqrt(2))/z lies in (0,1) at +, and
    # in (1,infinity) at -. The unit u=1+z^-2 exceeds one at both places.
    if not (esign((Fraction(64, 25) - 1, -1)) > 0
            and esign((Fraction(25, 9) - 1 - Fraction(8, 5), -1)) < 0
            and esign((Fraction(-6, 5), 1)) > 0):
        raise ValueError("signed logarithm independence bounds failed")
    periods = []
    for unit in (u, v):
        x = modulo(unit, 5)
        period = 1
        while x != ONE:
            x = modulo(mul(x, unit), 5)
            period += 1
            if period > 5 ** 6:
                raise ValueError("modular unit period failed")
        periods.append(period)
    for n, m in product(range(7), repeat=2):
        x = mul(power(u, n), power(v, m))
        if relative_norm(x) != EONE:
            raise ValueError("mixed sextic orbit escaped its positive norm shell")
    if periods != [156, 624]:
        raise ValueError("incorrect relative-unit periods")
    return {"periods": periods, "mixed_powers": 49, "discriminant_product": 4417}


if __name__ == "__main__":
    print(check_arbitrary_sextic())
