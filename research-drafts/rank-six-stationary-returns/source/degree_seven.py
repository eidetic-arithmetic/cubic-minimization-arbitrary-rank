"""Exact solitary full-carrier contact of projective field degree seven."""
from fractions import Fraction
from itertools import permutations


# z0 through z5, with coefficient followed by the three indices.
TERMS = (
    (4,0,0,1), (4,0,0,5), (-6,0,1,4), (-2,0,2,3), (-1,0,2,4),
    (1,0,3,3), (-3,0,3,5), (-1,0,4,4), (2,1,1,3), (1,1,1,4),
    (2,1,2,2), (-2,1,2,3), (-3,1,2,5), (1,1,3,4), (1,2,2,2),
    (1,2,2,4), (1,2,3,3), (-1,2,5,5), (1,4,4,4), (1,5,5,5),
)
ZERO = (0,) * 7
ONE = (1,) + (0,) * 6


def mono(k, coefficient=1):
    a = [0] * 7
    a[k % 7] = coefficient * 2 ** (k // 7)
    return tuple(a)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def mul(x, y):
    a = [0] * 7
    for i, c in enumerate(x):
        for j, d in enumerate(y):
            a[(i+j) % 7] += c * d * (1 if i+j < 7 else 2)
    return tuple(a)


def sign(x):
    if x == ZERO:
        return 0
    lo, hi = Fraction(1), Fraction(2)
    while True:
        if sum(a * (lo if a >= 0 else hi) ** i for i, a in enumerate(x)) > 0:
            return 1
        if sum(a * (hi if a >= 0 else lo) ** i for i, a in enumerate(x)) < 0:
            return -1
        mid = (hi + lo) / 2
        if mid ** 7 < 2:
            lo = mid
        else:
            hi = mid


def det(matrix, n):
    value = ZERO
    for perm in permutations(range(n)):
        term = ONE
        for row, col in enumerate(perm):
            term = mul(term, matrix[row][col])
        inversions = sum(perm[i] > perm[j] for i in range(n) for j in range(i+1,n))
        value = add(value, tuple(-c for c in term) if inversions % 2 else term)
    return value


def check_degree_seven(terms=TERMS):
    grad = [ZERO] * 6
    h = [[ZERO] * 5 for i in range(5)]
    for c, *indices in terms:
        for i, a in enumerate(indices):
            grad[a] = add(grad[a], mono(sum(indices)-a, c))
            for j, b in enumerate(indices):
                if i != j and a > 0 and b > 0:
                    h[a-1][b-1] = add(h[a-1][b-1], mono(sum(indices)-a-b, c))
    if any(t != ZERO for t in grad):
        raise ValueError("degree-seven ray is not singular")
    for i in range(5):
        h[i][i] = add(h[i][i], mono(0, Fraction(-1, 10)))
    if any(sign(det(h,n)) != 1 for n in range(1,6)):
        raise ValueError("transverse Hessian does not exceed one tenth")
    if sum(abs(c) for c, *_ in terms) != 39:
        raise ValueError("coefficient sum bound failed")
    for i, floor_value in enumerate((18089,19972,22051,24346,26880), start=1):
        target = 2 ** i * 16384 ** 7
        if not floor_value ** 7 <= target < (floor_value + 1) ** 7:
            raise ValueError("rational cone endpoint failed")
    return {"monomials": len(terms), "minors": 5, "degree": 7, "cone_scale": 16384}


if __name__ == "__main__":
    print(check_degree_seven())
