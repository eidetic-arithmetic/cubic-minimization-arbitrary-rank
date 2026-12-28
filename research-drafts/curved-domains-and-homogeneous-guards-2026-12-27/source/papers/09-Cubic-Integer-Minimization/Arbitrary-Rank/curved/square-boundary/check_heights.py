"""Independent checks for rational polynomial graphs and epigraphs."""

from math import isqrt
from random import Random

import sympy as S

from check_solver import check
from one_square import minimize_height

x, t, v = S.symbols("x t v")


def examples():
    # Empty graph, sparse integer graph and one algebraic identity of high degree.
    yield t, (x**3 - x + 1)/2, (), True, None, True
    yield (x-1)**2, x**5/2, (), True, 1, True
    yield (v-t)**2, (x**7-x)/7, (v,), True, 0, False
    yield (v-t)**2-x, (x**7-x)/7, (v,), True, -S.oo, False
    yield t**3 + (x-5)**2, x**6, (), True, 17, True
    yield (v-t)**2 + x**2, 0, (v,), False, 0, False
    yield t-x, x, (), False, 0, False
    yield t, S.Rational(-2, 3), (), False, 0, False
    yield t, S.Rational(-2, 3), (), True, None, True

    # A falling tail forbids a positive height matrix or a positive cube.
    yield (t+3)*v**2+1, -x**4, (v,), False, -S.oo, False
    yield t**3+v**2, -x**5+100*x, (v,), False, -S.oo, False
    yield t**3-t**2*v+v**2, x**5, (v,), False, -S.oo, False
    yield -t**3+v**2, x**5, (v,), False, -S.oo, False
    yield t**2*v + v**2 + t**3, x**6, (v,), False, -S.oo, False

    # A minimum high above the graph, and descent missed by just the graph.
    yield t**2-(x**2+50)*t, x**4, (), False, -729, True
    yield t**2-x**2*t, -x**4, (), False, -S.oo, False
    yield t**2-x**2*t, -x**4, (), True, 0, True
    yield t**2+x**3, -x**3, (), False, 0, True
    yield (t-7)**2 + (2*v-t)**2+(x+3)**2, x**3, (v,), False, 1, True
    yield (t-7)**2 + (2*v-t)**2+(x+3)**2, -x**3/2, (v,), False, 2, True
    yield (t-7)**2 + (2*v-t)**2, x**3, (v,), False, 1, False
    yield t**2+(v-t)**2-x, -x**4, (v,), False, -S.oo, False
    yield (t-x)**2 + (v+t)**2, -x**4, (v,), False, 0, False

    # Linear height in shifted coordinates and cancellation at the first height.
    yield (2*v-t)**2+t-x**3, x**3, (v,), False, 0, False
    yield (2*v-t)**2+t-x**3+x**2, x**3, (v,), False, 0, True
    yield (2*v-t)**2+1, -x**3, (v,), False, 1, False
    yield t**3+v**2, x**4-2*x**2, (v,), False, -1, True
    yield t*(2*v-t)**2 + t**3, x**6, (v,), False, 0, False
    yield t*(2*v-t)**2 + t**3+v**2, x**6, (v,), False, 0, True


def compare():
    # These nonnegative squares bound x, then t, then v separately.
    rng = Random(28122026)
    points = 0
    for i in range(60):
        degree = (2, 3, 4, 5, 6)[i % 5]
        sign = 1 if (i // 5) % 2 else -1
        equality = i % 3 == 0
        modulus = rng.randint(1, 3)
        g, l = rng.randint(-2, 2), rng.randint(-2, 2)
        a, b, c, p, e, r = (rng.randint(-3, 3) for _ in range(6))
        d = rng.randint(1, 3)
        cost = (x-a)**2+(2*t-p*x-b)**2+(d*v-e*t-r*x-c)**2
        numerator = sign*x**degree+g*x**2+l*x
        height = numerator/modulus
        best = a*a+b*b+c*c
        R = isqrt(best)
        for X in range(a-R, a+R+1):
            H = sign*X**degree+g*X**2+l*X
            B = p*X+b
            for T in range(-((R-B)//2), (B+R)//2 + 1):
                if modulus*T < H or (equality and modulus*T != H):
                    continue
                C = e*T+r*X+c
                for V in range(-((R-C)//d), (C+R)//d+1):
                    points += 1
                    best = min(best, (X-a)**2+(2*T-B)**2+(d*V-C)**2)
        ans = minimize_height(cost, height, x, t, (v,), equality=equality)
        check(ans, (x, t, v), cost, height-t, best, True, equality)
    print(f"independent triangular bounds: 60 minima, {points} feasible points")


if __name__ == "__main__":
    for n, (cost, height, free, eq, value, proper) in enumerate(examples(), 1):
        ans = minimize_height(cost, height, x, t, free, equality=eq)
        check(ans, (x, t, *free), cost, height-t, value, proper, eq)
    print(f"polynomial heights: {n} examples", flush=True)
    compare()
