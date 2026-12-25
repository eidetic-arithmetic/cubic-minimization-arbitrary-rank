"""Coefficientwise certificates for the cubic-irrational tangency obstruction."""
def tangency_checks():
    from fractions import Fraction as Q
    from itertools import permutations
    from math import gcd
    from exact import poly, var, check
    a, b, c, t = (var(i) for i in range(4))
    rows = [[a, poly(0), 2*b], [b, a, poly(0)], [poly(0), b, a]]
    determinant = poly(0)
    for p in permutations(range(3)):
        inversions = sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
        term = poly((-1)**inversions)
        for i, j in enumerate(p):
            term *= rows[i][j]
        determinant += term
    check(determinant == a**3+2*b**3, "pure cubic norm")
    check((t-1)**3 - 2 == t**3 - 3*t**2 + 3*t - 3, "Eisenstein at three")
    check(Q(52,5)**2 > 108 and Q(40,31)*Q(6,27)*Q(52,5) < 3, "Minkowski bound")
    # Multiplication in F2[T]/T^3, represented in three bits.
    def product2(m, n):
        result = 0
        for j in range(3):
            if n & (1 << j):
                result ^= m << j
        return result & 7
    squares = sorted({product2(z, z) for z in range(8)})
    twisted = sorted({product2(z, 3) for z in squares})
    check(squares == [0, 1, 4, 5] and twisted == [0, 3, 4, 7], "unit obstruction")
    # General chord/tangent identity after choosing conjugate roots.
    x = (a*a + b*b + c*c) * Q(1,3)
    y = -a*b*c
    s1 = a+b+c
    s2 = a*b + b*c + c*a
    z = x+s2
    cubic = (t-x+a*a)*(t-x+b*b)*(t-x+c*c)
    check(cubic - (-y-s1*(t-x))**2 == (t-x)*(t-z)**2, "rational half")
    check(9*t**4 - 8*t*(t**3-16) == t**4 + 128*t, "duplication numerator")
    check((a**3+128*c**6)-(a**3-16*c**6) == 144*c**6, "gcd divisor")
    for n in range(1, 90, 2):
        for d in range(1, 31):
            if gcd(n,d) == 1:
                g = gcd(n*(n**3+128*d**6), 4*d*d*(n**3-16*d**6))
                check(g in (1, 3, 9), "duplication valuation regression")
    check(3**4 > 9*3 and 5**3 < 2*4**3 and 2*32**3 < 41**3,
          "descent and algebraic counterexample intervals")
    norm6 = 4**3 + 2*(-2)**3
    n1, n2 = 41**3 + 2*(-32)**3, (-39)**3 + 2*32**3
    check(6**2 < norm6 < 7**2 and norm6 == 48, "degree-six twist")
    check(58**2 < n1 < 59**2 and 78**2 < n2 < 79**2 and (n1*n2)%25 in (5,10,15,20),
          "degree-twelve independent square classes")
    return dict(boundary_degrees=[6, 12], square_class_norms=[norm6, n1, n2],
                mordell_constant=-16, possible_index_primes=[2,3],
                mod_two_squares=squares, mod_two_twist=twisted,
                duplication_gcd_divides=9, real_extension_tangency=[5,4])
