from itertools import product
from fractions import Fraction


def relative_norm(a, b):
    # gamma = 2+sqrt(2), theta^3 = 2. Return the coefficients on 1,sqrt(2).
    c = tuple(ai+2*bi for ai,bi in zip(a,b))
    r = sum(weight*(ci**3 + 6*ci*bi*bi)
            for weight,ci,bi in zip((1,2,4), c, b))
    s = sum(weight*(3*ci*ci*bi + 2*bi**3)
            for weight,ci,bi in zip((1,2,4), c, b))
    for mask in range(8):
        multiplicands = [b[i] if mask & (1 << i) else c[i] for i in range(3)]
        coefficient = -6 * multiplicands[0] * multiplicands[1] * multiplicands[2]
        if mask.bit_count() % 2:
            s += coefficient * 2**(mask.bit_count()//2)
        else:
            r += coefficient * 2**(mask.bit_count()//2)
    return r, s


def _sextic_sign(coeffs):
    if not any(coeffs):
        return 0
    left, right = Fraction(1), Fraction(2)
    while True:
        total_lo = total_hi = 0
        for i,c in enumerate(coeffs):
            lo,hi = left**i,right**i
            if c < 0:
                lo,hi = hi,lo
            total_lo += c*lo
            total_hi += c*hi
        if total_lo > 0:
            return 1
        if total_hi < 0:
            return -1
        midpoint = (left+right)/2
        if midpoint**6 < 2:
            left = midpoint
        else:
            right = midpoint


def _real_read(a,b):
    c = tuple(ai+2*bi for ai,bi in zip(a,b))
    return (c[0], 2*b[2], c[1], b[0], c[2], b[1])


def _plus(left, right, factor=1):
    return tuple(x+factor*y for x,y in zip(left,right))


def _step(z):
    x,y,w = z
    return (x+2*y+2*w, x+y+2*w, x+y+w)


def sextic_norm_checks():
    one = (1,0,0,0,0,0)
    eta = (1,0,1,0,1,0)
    zero3 = (0,0,0)
    seeds = []
    for a in product(range(-5,6), repeat=3):
        for b in product(range(-2,3), repeat=3):
            if relative_norm(a,b) != (1,0):
                continue
            position = _real_read(a,b)
            if _sextic_sign(_plus(position,one,-1)) < 0:
                continue
            if _sextic_sign(_plus(eta,position,-1)) <= 0:
                continue
            if min(_sextic_sign(_real_read(a,zero3)), _sextic_sign(_real_read(b,zero3))) < 0:
                continue
            seeds.append((a,b))
    if seeds != [((1,0,0),(0,0,0))]:
        raise ValueError("sextic norm seed set mismatch")
    perturbed_nonzero = []
    for a,b in seeds:
        for exponent in range(24):
            if 2*relative_norm(a,b)[0] + a[0]**2 <= 3:
                perturbed_nonzero.append(exponent)
            if relative_norm(a,b) != (1,0):
                raise ValueError("unit step changed the relative norm")
            a,b = _step(a),_step(b)
    if perturbed_nonzero != [0,1]:
        raise ValueError("quadratic perturbation changed the expected returns")
    return {"perturbed_nonzero_exponents":perturbed_nonzero, "seed_count":len(seeds), "normalized_norm_one_seeds":[[*a,*b] for a,b in seeds],
            "unit_steps":24*len(seeds), "candidate_box_size":11**3*5**3}


if __name__ == '__main__':
    print(sextic_norm_checks())
