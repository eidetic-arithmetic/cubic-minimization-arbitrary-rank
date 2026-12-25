"""Finite integer/rational regressions for the dyadic modular interval reduction."""
from fractions import Fraction
from math import ceil, floor


def _require(condition, name):
    if not condition:
        raise ValueError(name)


def dyadic_strip_queries(a, b, c, d, left, right):
    """Return a Boolean or tuples (A,M,n,lower,upper) for the OR of queries."""
    _require(b > 0, "strip modulus")
    if left > right or c > d:
        return False
    if d-c >= b-1:
        return True
    n = right-left
    c -= a*left
    d -= a*left
    modulus = 1 << (16*b*(1+n)).bit_length()
    # Choosing the nearest odd integer, taking the upper odd in a tie.
    multiplier = (2*((modulus*a)//(2*b))+1) % modulus
    first = ceil(Fraction((4*c-1)*modulus, 4*b))
    last = floor(Fraction((4*d+1)*modulus, 4*b))
    start_turn, first = divmod(first, modulus)
    end_turn, last = divmod(last, modulus)
    if start_turn == end_turn:
        return [(multiplier, modulus, n, first, last)]
    _require(end_turn == start_turn+1, "cyclic strip length")
    return [(multiplier, modulus, n, first, modulus-1),
            (multiplier, modulus, n, 0, last)]


def _hit(args):
    a, modulus, n, low, high = args
    return any(low <= (a*j) % modulus <= high for j in range(n+1))


def floor_sum(n, m, a, b):
    """Sum floor((a*j+b)/m) for 0<=j<n, with signed a and b."""
    _require(n >= 0 and m > 0, "floor-sum data")
    ans = 0
    sign = 1
    while n:
        q_a, a = divmod(a, m)
        q_b, b = divmod(b, m)
        ans += sign*(q_a*n*(n-1)//2 + q_b*n)
        if a == 0:
            break
        height = (a*(n-1)+b)//m
        ans += sign*n*height
        n,m,a,b = height,a,m,m-b+a-1
        sign = -sign
    return ans


def _floor_sum_checks():
    tests = 0
    for m in range(1,18):
        for n in range(14):
            for a in (-23,-1,0,1,2,4,7,37):
                for b in (-25,-1,0,1,17):
                    expected = sum((a*j+b)//m for j in range(n))
                    _require(floor_sum(n,m,a,b) == expected, "reciprocal floor sum")
                    tests += 1
    max_stages = 0
    for w in [7,59,104,257,1027]:
        for s in sorted({1, w//5, w//3, (w+1)//2, w-1}):
            for d in (-1,1):
                modulus = 1 << w
                a0 = (1 << s)+d
                h, k = modulus, a0
                stages = 0
                while k:
                    h,k = k,h%k
                    stages += 1
                _require(stages <= 5, "long Euclidean chain for one shift")
                max_stages = max(max_stages, stages)
                # Whole permutation period gives exactly one visit per residue.
                # Use a translated sequence and an interval crossing midrange.
                b = (1 << (w//2))+3
                u, v = modulus//3,3*modulus//5
                count = floor_sum(modulus,modulus,a0,b+modulus-u)
                count -= floor_sum(modulus,modulus,a0,b+modulus-v-1)
                _require(count == v-u+1, "long-period interval count")
    return {"floor_sums":tests,"one_shift_stages":max_stages,"largest_shift_modulus_bits":1028}


def _native_wall_checks():
    wall_templates = [
        ((2,3,1),(-1,-2,1)),
        ((1,2,0),(-1,-2,1)),
        ((3,2,3),(-2,-3,3)),
        ((0,1,0),(0,-1,0)),
        ((1,2,-5),(-1,2,4)),
        ((0,1,4),(0,-1,4)),
    ]
    wall_box = ((1,0,4),(-1,0,4),(0,1,4),(0,-1,4))
    channels = [[0,0],[0,0]]
    tests = 0
    for extra in wall_templates:
        walls = wall_box+extra
        for slope, offset in ((0,0), (1,0), (2,1), (-3,1), (5,-1)):
            for score_cutoff in (0,1,2,4,16,47):
                for strict in (True,False):
                    witness = boundary = core = False
                    for x in range(-4,5):
                        center = Fraction(slope*x+offset,2)
                        def accept(y):
                            cost = x*x+4*(y-center)**2
                            return cost < score_cutoff if strict else cost <= score_cutoff
                        for y in range(-4,5):
                            slacks = [d-a*x-b*y for a,b,d in walls]
                            if min(slacks) >= 0 and accept(y):
                                witness = True
                                if any(g < abs(b) for g,(_,b,_) in zip(slacks,walls)):
                                    boundary = True
                        if all(a*x+b*center <= d-Fraction(abs(b),2) for a,b,d in walls):
                            core |= accept(floor(center+Fraction(1,2)))
                    _require(witness == (boundary or core), "native wall reduction")
                    channels[int(boundary)][int(core)] += 1
                    tests += 1
    _require(all(c for row in channels for c in row), "missing wall acceptance channel")
    return {"wall_cases":tests,"boundary_core_table":channels}


def odd_window_tests():
    cases = 0
    splits = 0
    # Includes negative indices, wraps, exact targets and full/empty windows.
    for b in range(1, 12):
        for a in (-31, -b, 0, 1, 7, 37):
            for left, right in ((-5, 3), (0, 0), (5, 9), (1, 0)):
                for c in range(-b-1, b+2):
                    for width in sorted({-1, 0, 1, b//2, b-1, b+2}):
                        d = c+width
                        queries = dyadic_strip_queries(a,b,c,d,left,right)
                        answer = queries if isinstance(queries,bool) else any(map(_hit,queries))
                        expected = any(ceil(Fraction(a*j-d,b)) <= floor(Fraction(a*j-c,b))
                                       for j in range(left,right+1))
                        _require(answer == expected, "strip/window mismatch")
                        if isinstance(queries,list) and len(queries)==2:
                            splits += 1
                        cases += 1

    # Pointwise: the inverse strictly convex embedding preserves both signs.
    ellipse_hits = 0
    ellipse_cases = 0
    for w in range(1,5):
        modulus = 1 << w
        for a in range(1,modulus,2):
            for n in sorted({0,1,modulus//2,modulus-1}):
                bound = 1 << (2*(n+1)).bit_length()
                for c in range(modulus):
                    for d in sorted({c, (modulus-1+c)//2, modulus-1}):
                        embedded = False
                        for j in range(n+1):
                            k0 = (a*j)//modulus
                            for k in (k0-1,k0,k0+1):
                                t = a*j-modulus*k
                                score = (2*t-c-d)**2 * bound**2 + j*j - (d-c+1)**2 * bound**2
                                _require((score < 0) == (c <= t <= d), "strict ellipse embedding")
                                _require(score != 0, "weak ellipse embedding")
                                embedded |= score < 0
                        _require(embedded == _hit((a,modulus,n,c,d)), "inverse odd window")
                        ellipse_hits += int(embedded)
                        ellipse_cases += 1
    sample = dyadic_strip_queries(7,9,8,10,0,5)
    return {**_floor_sum_checks(),**_native_wall_checks(),"strip_cases":cases,"split_windows":splits,
            "embedded_windows":ellipse_cases,"embedded_yes":ellipse_hits,
            "seam_example":[list(row) for row in sample]}


if __name__ == "__main__":
    print(odd_window_tests())
