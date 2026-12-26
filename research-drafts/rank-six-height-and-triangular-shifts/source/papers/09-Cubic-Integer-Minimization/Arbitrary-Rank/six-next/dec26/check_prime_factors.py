"""Finite identities used in prime-factors.md."""
from itertools import combinations, product
from math import comb, prod


def local():
    for n in range(3,8):
        for p in (2,3,5):
            counts = [0]*(n+1)
            for x in product(range(p), repeat=n):
                counts[x.count(0)] += 1
            assert counts[0] == (p-1)**n
            assert counts[0]+counts[1] == (p-1)**n+n*(p-1)**(n-1)
            assert counts[n] == 1
    print('local probabilities passed')


def band():
    def one(x,k):
        partial = sum((-1)**i*comb(x,i) for i in range(k+1))
        err = comb(x,k+1)
        assert partial-err <= (x == 0) <= partial
        return partial,err
    for counts in product(range(12),repeat=3):
        data = [one(x,k) for x,k in zip(counts,(2,4,4))]
        upper = prod(v for v,e in data)
        lower = upper - sum(e*prod(v for i,(v,_) in enumerate(data) if i!=j)
                            for j,(_,e) in enumerate(data))
        assert lower <= (max(counts)==0) <= upper
    print('band inequalities passed')


def elimination():
    for t in (1,2,6,30,210):
        # Two successive determinant-one shears of the standard basis.
        rows = ((1,t,t*t),(t,1+t*t,t*(1+t*t)),(0,0,1))
        for a,b in combinations(rows,2):
            for p in (2,3,5,7,11):
                i = next(j for j in range(3) if a[j] % p)
                c = [a[i]*y-b[i]*x for x,y in zip(a,b)]
                assert c[i]==0 and any(z%p for z in c)
                for k in product(range(4),repeat=3):
                    def value(v):
                        return sum(r*s for r,s in zip(v,k)) % p
                    assert (value(a)==value(b)==0) == (value(a)==value(c)==0)
    print('unimodular elimination passed')


if __name__ == '__main__':
    local()
    band()
    elimination()
