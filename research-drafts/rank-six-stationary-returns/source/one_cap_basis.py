"""Independent finite checks of the prescribed dyadic cap and 13 norm factor."""
from fractions import Fraction


def _norm_sq(row1, row2, point):
    i, j = point
    return sum((i * x + j * y)**2 for x, y in zip(row1, row2))


def _exact_shortest_sq(row1, row2):
    # Lagrange reduction; an independent exact reference on explicit small integers.
    u, v = row1, row2
    while True:
        a = sum(x*x for x in u)
        b = sum(x*x for x in v)
        if a > b:
            u, v = v, u
            continue
        c = sum(x*y for x, y in zip(u, v))
        if 2*abs(c) <= a:
            return a
        k = (2*c + a) // (2*a)
        v = tuple(y - k*x for x, y in zip(u, v))


def _one_scale(row1, row2):
    a = sum(x*x for x in row1)
    det = row1[0]*row2[1] - row1[1]*row2[0]
    if not a or not det:
        raise ValueError('invertible frame required')
    delta = Fraction(abs(det), a)
    if delta >= 1:
        return (1, 0), (0, 1)
    sigma = Fraction(-sum(x*y for x, y in zip(row1, row2)), a)
    n = 1
    while 4*n*n*delta <= 1:
        n *= 2
    den = 1
    while den <= n or den*delta < 4:
        den *= 2
    anum = 2*((den*sigma)//2)+1
    s = Fraction(anum, den)
    # Explicit exhaustive Farey lookup to decouple this check from any half-gcd implementation.
    lower = max(Fraction((s*q)//1, q) for q in range(1,n+1))
    upper = min(Fraction((s*q)//1 + 1, q) for q in range(1,n+1))
    endpoints = [(lower.numerator,lower.denominator),(upper.numerator,upper.denominator)]
    endpoints.sort(key=lambda z: (z[0]-s*z[1])**2 +(delta*z[1])**2)
    (p,q),(r,t) = endpoints
    if p*t-q*r == -1:
        r,t = -r,-t
    return (p,q),(r,t)


def one_cap_fixtures():
    import random
    rng = random.Random(44392)
    matrices = [((1,0),(0,1)), ((1,2),(40,81)),((123,122),(-244,-242)),
                ((100,1),(1,0)),((0,1),(1,4)),((-20,0),(40,-1))]
    for _ in range(700):
        u = (rng.randrange(-20,21),rng.randrange(-20,21))
        v = (rng.randrange(-50,51),rng.randrange(-50,51))
        if u[0]*v[1] != u[1]*v[0]:
            matrices.append((u,v))
    for u,v in matrices:
        (p,q),(r,t) = _one_scale(u,v)
        if p*t-q*r != 1:
            raise ValueError('nonunimodular output')
        if _norm_sq(u,v,(p,q)) > 169*_exact_shortest_sq(u,v):
            raise ValueError('13 approximation failed')
    return len(matrices)


if __name__ == '__main__':
    print(one_cap_fixtures(), 'one-scale checks passed')


def _dot(u,v):
    return sum(a*b for a,b in zip(u,v))


def _combine(i,u,j,v):
    return tuple(i*a+j*b for a,b in zip(u,v))


def _nearest(x):
    return (2*x.numerator+x.denominator)//(2*x.denominator)


def one_scale_exact(row1,row2):
    """Return a Lagrange-reduced basis in native coefficient coordinates."""
    z,w = _one_scale(row1,row2)
    u = _combine(z[0],row1,z[1],row2)
    v = _combine(w[0],row1,w[1],row2)
    k = _nearest(Fraction(_dot(u,v),_dot(u,u)))
    w = _combine(1,w,-k,z)
    v = _combine(1,v,-k,u)
    c = Fraction(_dot(u,v),_dot(u,u))
    indices = [(1,0)]
    for j in range(-26,27):
        if j:
            indices.append((_nearest(-j*c),j))
    i,j = min(indices,key=lambda ij:_dot(x:=_combine(ij[0],u,ij[1],v),x))
    h,l = next((h,l) for h in range(-26,27) for l in range(-26,27) if i*l-j*h == 1)
    best = _combine(i,z,j,w)
    mate = _combine(h,z,l,w)
    s = _combine(i,u,j,v)
    t = _combine(h,u,l,v)
    shift = _nearest(Fraction(_dot(s,t),_dot(s,s)))
    return best,_combine(1,mate,-shift,best)


def one_scale_exact_fixtures():
    import random
    rng = random.Random(42945)
    examples = [((10000001,-793),(12716394,-1008)),
                ((27,3),(-14,12)),((1,0),(0,10)),((3,1),(4,2))]
    for _ in range(600):
        u = (rng.randrange(-125,126),rng.randrange(-125,126))
        v = (rng.randrange(-300,301),rng.randrange(-300,301))
        if u[0]*v[1] != u[1]*v[0]:
            examples.append((u,v))
    for u,v in examples:
        (p,q),(r,t) = one_scale_exact(u,v)
        s = _combine(p,u,q,v)
        w = _combine(r,u,t,v)
        if abs(p*t-q*r) != 1 or _dot(s,s) != _exact_shortest_sq(u,v):
            raise ValueError('inexact first minimum or basis determinant')
        if _dot(s,s) > _dot(w,w) or 2*abs(_dot(s,w)) > _dot(s,s):
            raise ValueError('output is not Lagrange reduced')
    return len(examples)


if __name__ == '__main__':
    print(one_scale_exact_fixtures(),'exact one-scale reconstructions passed')
