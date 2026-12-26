"""Exact finite checks of the lattice tests in flags.tex (standard Python)."""
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random


def box_tests():
    rng = Random(402)
    pts = list(product(range(6), repeat=2))
    for _ in range(250):
        rows = [(1,0,0), (0,1,0), (-1,0,5), (0,-1,5)]
        rows += [tuple(rng.randint(-6,6) for _ in range(3)) for _ in range(3)]
        def slacks(pt):
            x,y = pt
            return [a*x+b*y+c for a,b,c in rows]
        feasible = [p for p in pts if min(slacks(p)) >= 0]
        if feasible:
            def shell(p):
                return [v.bit_length() for v in slacks(p)]
            assert sum(shell(p)==shell(feasible[0]) for p in feasible)==1
    print("Checked 250 dyadic slack systems.")


def reconstructions():
    primes = [2,3,5,7,11,13,17,19,23]
    # The chosen chart uses the first coordinate. Drop primes losing rank.
    for x in range(1,33):
        for y in range(-32,33):
            good = [p for p in primes if x%p]
            m = prod(good)
            assert m > 2*32**2
            c = sum((y*pow(x,-1,p)%p)*(m//p)*pow(m//p,-1,p) for p in good)%m
            for d in range(6):
                ratios = []
                for v in range(1,2**d+1):
                    u = (c*v + m//2)%m - m//2
                    if abs(u)<=32:
                        ratios.append((u,v))
                if ratios:
                    assert ratios == [(F(y,x).numerator, F(y,x).denominator)]
                    break
            else:
                raise AssertionError
    print("Checked 2080 modular reconstructions, including bad primes.")


def rounding():
    # A form indefinite over R, strictly positive on the signed lattice box.
    # The short vectors at this scale span the line through (1,1).
    D = 1<<14
    H = 10*D**2
    def Q(x,y):
        return H*(x-y)**2+8*D*x*(x-y)+x*x
    assert Q(4*D,4*D+1)<0
    for x in range(-D,D+1):
        assert Q(x,x)==x*x
        assert min(Q(x,x-1), Q(x,x+1))>0
    delta = F(1,256)
    scale = F(1,2**18)
    assert F(2,D**2)+scale < delta**2
    assert scale*(H-8*D**2)>delta**2
    for den in (2,3,5,7,13):
        for j in range(-den,den):
            v = F(j,den)
            t = v-v.__floor__()
            assert (1-t)*Q(int(v//1),int(v//1))+t*Q(int(v//1)+1,int(v//1)+1)==Q(v,v)+t*(1-t)
    print("Checked a genuinely indefinite centered test and rounding variance.")


def centered():
    # Sample exact systems with large, nontrivially rounded slacks.
    n = 5
    delta = F(1,64*n*n)
    M = 1 << 15
    assert 4*n/delta <= M < 8*n/delta
    for shift in range(70):
        # x+y=N, 2x-y=H. Include a lower and upper slack per variable.
        x = 10**7+shift*127
        y = 9**8+shift*613
        s = [x,y,2**29-x,2**29-y]
        D = [1<<(a.bit_length()-3) for a in s]
        c = [a-a%(d//M) for a,d in zip(s,D)]
        z = [1]+[a-b for a,b in zip(s,c)]
        assert all(0<=r<=d//M for r,d in zip(z,[M]+D))
        A = [[-x-y+c[0]+c[1],1,1,0,0],[-2*x+y+2*c[0]-c[1],2,-1,0,0],
             [-2**29+c[0]+c[2],1,0,1,0],[-2**29+c[1]+c[3],0,1,0,1]]
        j = 90
        def metric(v):
            return (sum(F(r*r,d*d)+F(r*r,1<<j) for r,d in zip(v,[M]+D))+
                    sum(sum(a*r for a,r in zip(row,v))**2 for row in A))
        assert metric(z)<=delta**2
        for i in range(1,n):
            w = z.copy()
            w[i]+=1
            assert metric(w)>=1
    print("Checked 70 homogenizations and nearby failed equations.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    box_tests()
    reconstructions()
    rounding()
    centered()
