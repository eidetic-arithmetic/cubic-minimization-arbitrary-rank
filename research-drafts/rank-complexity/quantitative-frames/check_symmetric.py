"""Exact finite checks for the symmetric comparison and exterior gap.
Only the Python standard library is needed. No floating point arithmetic.
"""
from fractions import Fraction as F
from itertools import permutations, combinations
from math import prod


def size(x, p):
    if p == 0 or not x:
        return abs(x)
    y = F(x)
    def val(t):
        v = 0
        while t % p == 0:
            t //= p
            v += 1
        return v
    return F(p)**(val(y.denominator)-val(y.numerator))


def check(z, vel, p):
    m = len(z)-1
    assert z[0] == vel[0] == 0 and len(set(z)) == m+1
    edges = list(permutations(range(m+1), 2))
    d = {(i,j): F(z[i]-z[j]) for i,j in edges}
    dd = {(i,j): F(vel[i]-vel[j]) for i,j in edges}
    ranks = sorted(edges, key=lambda a: size(d[a],p))
    N = len(edges)
    b = {a: (sum(a)*7 + 3*a[0]) % (2*N+2) for a in edges}
    w = {a: (2*N+2)*i for i,a in enumerate(ranks)}
    tau = min(size(j,p) for j in range(1,m+1)) if p else F(1,m)
    far = {a: [c for c in edges if size(d[a]-d[c],p) >= tau*size(d[a],p)]
           for a in edges}

    def mon(vals):
        return prod(size(vals[a],p)**(w[a]+b[a]) for a in edges)

    target = mon(d)
    count = 0
    a0 = ranks[N//3]
    for perm in permutations(range(1,m+1)):
        q = (0,)+perm
        vals = {(i,j): d[q[i],q[j]] for i,j in edges}
        dots = {(i,j): dd[q[i],q[j]] for i,j in edges}
        assert mon(vals) <= target
        # Evaluate the frozen interpolating polynomial and first variation.
        f = vals[a0]/d[a0]-1
        df = dots[a0]/d[a0]
        for a in edges:
            for c in far[a]:
                h = (vals[a]-d[c])/(d[a]-d[c])
                dh = dots[a]/(d[a]-d[c])
                f, df = f*h*h, df*h*h+2*f*h*dh
                if not h:
                    break
            if f == df == 0:
                break
        assert f == 0
        assert df == (dd[a0]/d[a0] if q == tuple(range(m+1)) else 0)
        count += 1
    return count


def exterior(n, k):
    # Combinatorial step after passing to a minimum basis.
    # For every basis wedge direction off the initial Pluecker line,
    # some complementary determinant uses a later missing index.
    sets = list(combinations(range(n),k))
    total = 0
    for I in sets[1:]:
        J = tuple(j for j in range(n) if j not in I)
        assert any(j<k for j in J)
        for lengths in ([1]*k+[100]*(n-k), [2**(i*i) for i in range(n)]):
            assert (prod(lengths[i] for i in I)*lengths[k-1] >=
                    prod(lengths[:k])*lengths[k])
        total += 1
    return total


if __name__ == "__main__":
    examples = [[0,1,-1], [0,1,2,3], [0,7,7+7**7,-7,5**5],
                [0,3,4,5,6,3**9+4]]
    total = sum(check(z,[i*i for i in range(len(z))],p)
                for z in examples for p in (0,2,3,5,7,11))
    print("Place and permutation checks",total)
    print("Exterior component inequalities",
          sum(exterior(n,k) for n in range(2,12) for k in range(1,n)))
