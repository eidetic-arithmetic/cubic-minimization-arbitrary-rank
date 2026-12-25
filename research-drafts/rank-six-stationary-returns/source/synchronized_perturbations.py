"""Exact fixtures for the zero-plane and synchronized double-contact returns."""
from fractions import Fraction
from itertools import combinations


def _bounded_six(cap):
    # Six entries of total at most cap, including an implicit slack entry.
    for separators in combinations(range(cap+6),6):
        last = -1
        values = []
        for stop in separators:
            values.append(stop-last-1)
            last = stop
        yield values


def _trace_norm(a,b):
    c = [ai+2*bi for ai,bi in zip(a,b)]
    cubes = sum(weight*(ci**3+6*ci*bi**2)
                for weight,ci,bi in zip((1,2,4),c,b))
    product = (c[0]*c[1]*c[2]+2*(c[0]*b[1]*b[2]+b[0]*c[1]*b[2]+b[0]*b[1]*c[2]))
    return 2*(cubes-6*product)


def _zero_plane_score(a,b):
    c = [ai+2*bi for ai,bi in zip(a,b)]
    q2 = 6*(c[0]**2-2*b[0]**2)-12*(c[1]*c[2]-2*b[1]*b[2])
    return _trace_norm(a,b) + q2 + 60*c[0]


# Coordinates on 1,t,t^2 in Q(t), t^3=2.
ZERO = (Fraction(0),)*3
ONE = (Fraction(1),Fraction(0),Fraction(0))
T = (Fraction(0),Fraction(1),Fraction(0))
T2 = (Fraction(0),Fraction(0),Fraction(1))


def _add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def _scale(s,a):
    return tuple(s*x for x in a)


def _mul(a,b):
    out = list(ZERO)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            degree = i+j
            out[degree%3] += (2 if degree>=3 else 1)*x*y
    return tuple(out)


def _dot(values, row):
    total = ZERO
    for x,y in zip(values,row):
        total = _add(total,_mul(x,y))
    return total


def _idempotent_square(e):
    # The independent interpolation variable also satisfies X^3=2.
    out = [ZERO]*3
    for i,x in enumerate(e):
        for j,y in enumerate(e):
            degree = i+j
            term = _scale(2 if degree>=3 else 1,_mul(x,y))
            out[degree%3] = _add(out[degree%3],term)
    return tuple(out)


def _restricted_double_q(a,b):
    c = [_add(x,_scale(2,y)) for x,y in zip(a,b)]
    # This is D_1 G, differentiated in the native a_0 coordinate.
    first = _add(_mul(c[0],c[0]),_scale(2,_mul(b[0],b[0])))
    second = _add(_mul(c[1],c[2]),_scale(2,_mul(b[1],b[2])))
    derivative = _add(_scale(6,first),_scale(-12,second))
    linear = _add(a[0],_scale(-1,b[1]))
    return _add(derivative,_mul(linear,linear))


def _zero_plane_checks():
    # For the actual threshold the unnormalized embedding Y=X_- is at least
    # half the sum of native entries. The accompanying derivation gives Y<6
    # at score <=0, so this finite box is exhaustive.
    solutions = []
    count = 0
    for x in _bounded_six(11):
        count += 1
        if _zero_plane_score(x[:3],x[3:]) <= 0:
            solutions.append(x)
    expected = [[0,0,0,0,0,0],[0,1,1,0,0,0]]
    if sorted(solutions) != expected or count != 12376:
        raise ValueError("zero-plane bounded enumeration mismatch")
    # alpha=n(t+t^2) has q_2+q_1=-12n^2 on this same native cone.
    for n in range(1,17):
        a,b = (0,n,n),(0,0,0)
        if _zero_plane_score(a,b)-_trace_norm(a,b) != -12*n*n:
            raise ValueError("separate unbounded quadratic fixture mismatch")
    return {"box_sum_cap":11, "box_points":count, "threshold":0,
            "accepted":expected, "separate_quadratic_drift":-12}


def _double_checks():
    inv_t = _scale(Fraction(1,2),T2)
    e = (_scale(Fraction(1,3),ONE),_scale(Fraction(1,3),inv_t),
         _scale(Fraction(1,6),T))
    if (_idempotent_square(e) != e or _dot(e,(ONE,T,T2)) != ONE
            or _mul(T,inv_t) != ONE):
        raise ValueError("cubic interpolation idempotent failed")
    empty = (ZERO,)*3
    m00 = _restricted_double_q(e,empty)
    m11 = _restricted_double_q(empty,e)
    both = _restricted_double_q(e,e)
    m01 = _scale(Fraction(1,2),_add(both,_scale(-1,_add(m00,m11))))
    if _mul(m00,m11) != _mul(m01,m01) or m00==ZERO:
        raise ValueError("stationary restriction is not rank one")
    u,v = _scale(9,m00),_scale(9,m01)
    if (u,v) != (ONE,_scale(-1,inv_t)):
        raise ValueError("cubic matrix row mismatch")
    # Tr_k/Q(r)=3 times the constant coefficient in the pure cubic basis.
    row = [3*_mul(f,basis)[0] for f in (u,v) for basis in (ONE,T,T2)]
    if row != [3,0,0,0,-3,0] or _add(_mul(u,inv_t),v)!=ZERO:
        raise ValueError("native trace row reconstruction mismatch")
    return {"native_trace_row":[int(z) for z in row], "stationary_rank":1,
            "root_direction_k_basis":["1/t","1"], "idempotent_verified":True}


def check_sync_perturbations():
    return {"zero_plane":_zero_plane_checks(), "synchronized_double":_double_checks()}


if __name__ == "__main__":
    import json
    print(json.dumps(check_sync_perturbations(),sort_keys=True))
