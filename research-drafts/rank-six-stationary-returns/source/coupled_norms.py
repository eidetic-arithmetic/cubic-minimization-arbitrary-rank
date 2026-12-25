"""Exact finite arithmetic fixtures for coupled cubic norm-shell returns."""
from fractions import Fraction
from itertools import product


def _mul(d,p,q):
    out=[0,0,0]
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            k=i+j
            out[k%3]+=a*b*(d if k>=3 else 1)
    return tuple(out)


def _norm(d,p):
    a,b,c=p
    return a**3+d*b**3+d*d*c**3-3*d*a*b*c


def _minus(p,q):
    return tuple(a-b for a,b in zip(p,q))


def _real_sign(d,v):
    if not any(v):
        return 0
    l,r=Fraction(1),Fraction(2)
    while True:
        lows=[a*(l**i if a>=0 else r**i) for i,a in enumerate(v)]
        highs=[a*(r**i if a>=0 else l**i) for i,a in enumerate(v)]
        if sum(lows)>0:
            return 1
        if sum(highs)<0:
            return -1
        mid=(l+r)/2
        if mid**3<d:
            l=mid
        else:
            r=mid


def _powers(d,u,n):
    z=(1,0,0)
    out=[]
    for _ in range(n):
        out.append(z)
        z=_mul(d,z,u)
    return out


def _period(d,u,m):
    r=(1,0,0)
    for k in range(1,m**3+1):
        r=tuple(a%m for a in _mul(d,r,u))
        if r==(1,0,0):
            return k
    raise AssertionError("unit period exceeded residue bound")


def finite_shared_wall_certificate():
    """Exhaust the actual six-dimensional threshold-two instance in the paper."""
    units = {2: (1, 1, 1), 3: (4, 3, 2)}
    one = (1, 0, 0)
    seeds = {}
    for d, unit in units.items():
        # Under 1 <= s < unit < 13 the trace bounds put every coordinate in [-5,5].
        if _real_sign(d, _minus((13, 0, 0), unit)) <= 0:
            raise ValueError("seed box bound")
        shell = [p for p in product(range(-5, 6), repeat=3)
                 if _norm(d, p) == 1 and _real_sign(d, _minus(p, one)) >= 0
                 and _real_sign(d, _minus(unit, p)) > 0]
        if shell != [one]:
            raise ValueError("incomplete norm-one seed list")
        seeds[str(d)] = [list(p) for p in shell]
    # t >= t' and x <= x' imply Y < 100 and X < 96 by the trace estimate.
    # alpha/beta < 9/10 and alpha < 3/2 certify the two rational constants.
    if not (2*1000 < 3*729 and 2*8 < 27 and 3**5 > 96 and 10**2 >= 100):
        raise ValueError("separated leading ratios")
    if (_real_sign(2, _minus(units[2], (3, 0, 0))) <= 0 or
            _real_sign(3, _minus(units[3], (10, 0, 0))) <= 0):
        raise ValueError("unit growth bound")
    accepted = []
    for n, p in enumerate(_powers(2, units[2], 5)):
        for m, q in enumerate(_powers(3, units[3], 2)):
            if p[0] >= q[0] >= 1 and p[1] <= q[1]:
                accepted.append([n, m, list(p), list(q)])
    if accepted != [[0, 0, list(one), list(one)]]:
        raise ValueError("shared-wall terminal")
    return {"all_norm_one_seeds": seeds, "upper_exponents": [4, 1],
            "accepted": accepted, "strict_height_wall_feasible": False}


def two_clock_checks():
    one=(1,0,0)
    units={2:((1,1,1),(-1,1,0)),3:((4,3,2),(-2,0,1))}
    orbits={}; seed_counts={}; lifted=0; periodic_checks=0
    for d,(u,inv) in units.items():
        if _mul(d,u,inv)!=one or _norm(d,u)!=1:
            raise ValueError("cubic unit")
        orbits[d]=_powers(d,u,64)
        seeds=set()
        for p in product(range(8),repeat=3):
            N=_norm(d,p)
            if not 1<=N<=40:
                continue
            s=p; n=0
            while _real_sign(d,_minus(s,u))>=0:
                s=_mul(d,s,inv)
                n+=1
            if _real_sign(d,_minus(s,one))<0 or _norm(d,s)!=N:
                raise ValueError("norm strip reduction")
            recovered=s
            for _ in range(n):
                recovered=_mul(d,recovered,u)
            if recovered!=p:
                raise ValueError("unit seed reconstruction")
            seeds.add((N,s))
            lifted+=1
        seed_counts[str(d)]=len(seeds)
        for m in (2,3,5):
            period=_period(d,u,m)
            for k in range(20):
                check=orbits[d][k]
                for _ in range(period):
                    check=tuple(a%m for a in _mul(d,check,u))
                if any((a-b)%m for a,b in zip(check,orbits[d][k])):
                    raise ValueError("wrong residue return")
                periodic_checks+=1
    # On these two actual progressions demand 2 < t/s < 3 plus mixed parity.
    open_return=None
    for m,z in enumerate(orbits[3]):
        if m<1:
            continue
        for n,x in enumerate(orbits[2]):
            if n%2==1 and m%3==1 and 2*z[0]<x[0]<3*z[0] and (x[1]+z[2])%2==1:
                open_return=[n,m,list(x),list(z)]
                break
        if open_return:
            break
    if open_return is None:
        raise ValueError("open-strip return missing")
    # Verify a finite sample of slices proposed as an affine cover is escaped by
    # an accepted INTERNAL crossing. The paper rules out every finite family.
    exclusions=[([0,0,0,1,0,0],4),([0,0,0,0,1,-1],0),
                ([1,0,0,-2,0,0],0),([1,-1,1,0,0,0],0),([0,1,-1,1,-1,0],0)]
    escaped=None
    for m,q in enumerate(orbits[3]):
        for n,p in enumerate(orbits[2]):
            t,x,y=p
            if t<=q[0]+1:
                continue
            if any(sum(a*b for a,b in zip(row,p+q))==k for row,k in exclusions):
                continue
            cost=_norm(2,p)+_norm(3,q)
            if cost!=2 or not (_norm(2,(t-1,x,y))>1 and _norm(2,(t+1,x,y))>1):
                raise ValueError("accepted crossing identity")
            escaped=[n,m,list(p),list(q)];break
        if escaped:
            break
    if not escaped:
        raise ValueError("spurious affine cover on fixtures")
    return dict(separated_walls=finite_shared_wall_certificate(), seed_roundtrips=lifted,distinct_norm_seeds=seed_counts,
                verified_periods=periodic_checks,open_wall_return=open_return,
                hyperplanes_escaped=len(exclusions),interior_crossing=escaped)


if __name__=="__main__":
    print(two_clock_checks())
