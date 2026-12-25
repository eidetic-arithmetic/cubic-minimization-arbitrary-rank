"""Rational polynomial and integral matrix arithmetic for the certificate checker."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm


class Poly(dict):
    """A monomial is the sorted tuple of its variable indices, with repetition."""
    def __init__(self, terms=()):
        super().__init__((m, Q(c)) for m, c in dict(terms).items() if c)

    def __add__(self, other):
        out = dict(self)
        for m, c in poly(other).items():
            out[m] = out.get(m, 0) + c
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.items()})

    def __sub__(self, other):
        return self + (-poly(other))

    def __rsub__(self, other):
        return poly(other) - self

    def __mul__(self, other):
        out = {}
        for m, c in self.items():
            for n, d in poly(other).items():
                key = tuple(sorted(m + n))
                out[key] = out.get(key, 0) + c*d
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, k):
        if k < 0:
            raise ValueError("negative polynomial power")
        v = poly(1)
        for _ in range(k):
            v *= self
        return v

    def subst(self, coords):
        out = Poly()
        for m, c in self.items():
            v = poly(c)
            for i in m:
                v *= coords[i]
            out += v
        return out

    def at(self, coords):
        return self.subst(coords).get((), Q(0))

    def derivative(self, i):
        return Poly({m[:m.index(i)]+m[m.index(i)+1:]: c*m.count(i)
                     for m, c in self.items() if i in m})

    def data(self):
        return [[list(m), str(c)] for m, c in sorted(self.items())]

    @classmethod
    def read(cls, data):
        p = cls({tuple(m): Q(c) for m,c in data})
        check(p.data() == data and all(list(m) == sorted(m) and
              all(type(i) is int and i >= 0 for i in m) for m in p),
              "noncanonical polynomial")
        return p


def check(test, message):
    if not test:
        raise ValueError(message)


def poly(v):
    return v if isinstance(v, Poly) else Poly({(): Q(v)})


def var(i):
    return Poly({(i,): 1})


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mv(a, v):
    return [sum(x*y for x,y in zip(row,v,strict=True)) for row in a]


def mm(a, b):
    return [[sum(x*y for x,y in zip(row,col,strict=True))
             for col in zip(*b,strict=True)] for row in a]


def transpose(a):
    return list(map(list, zip(*a,strict=True)))


def solve(a, b):
    """Unique rational solution of a possibly rectangular full-column-rank system."""
    mat = [[Q(t) for t in row]+[Q(v)] for row,v in zip(a,b,strict=True)]
    n = len(a[0]) if a else 0
    rank = 0
    for j in range(n):
        pivot = next((i for i in range(rank,len(mat)) if mat[i][j]), None)
        if pivot is None:
            return None
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        u = mat[rank][j]
        mat[rank] = [x/u for x in mat[rank]]
        for i, row in enumerate(mat):
            if i != rank and row[j]:
                mat[i] = [x-row[j]*y for x,y in zip(row,mat[rank])]
        rank += 1
    if any(row[-1] for row in mat[rank:]):
        return None
    return [row[-1] for row in mat[:rank]]


def inverse(a):
    cols = [solve(a,col) for col in eye(len(a))]
    check(all(col is not None for col in cols), "singular matrix")
    return transpose(cols)


def smith(a):
    """Return U,S,V with U A V = S using only invertible integral operations."""
    s = [row[:] for row in a]
    m, n = len(a), len(a[0])
    u, v = eye(m), eye(n)

    def rowop(dst, src, k):
        for z in (s,u):
            z[dst] = [x+k*y for x,y in zip(z[dst],z[src])]

    def colop(dst, src, k):
        for z in (s,v):
            for row in z:
                row[dst] += k*row[src]

    def rs(i,j):
        for z in (s,u):
            z[i],z[j] = z[j],z[i]

    def cs(i,j):
        for z in (s,v):
            for row in z:
                row[i],row[j] = row[j],row[i]

    for k in range(min(m,n)):
        loc = next(((i,j) for i in range(k,m) for j in range(k,n) if s[i][j]),None)
        if loc is None:
            break
        rs(k,loc[0]); cs(k,loc[1])
        while True:
            i = next((i for i in range(k+1,m) if s[i][k]),None)
            if i is not None:
                rowop(i,k,-(s[i][k]//s[k][k]))
                if s[i][k]:
                    rs(i,k)
                continue
            j = next((j for j in range(k+1,n) if s[k][j]),None)
            if j is not None:
                colop(j,k,-(s[k][j]//s[k][k]))
                if s[k][j]:
                    cs(j,k)
                continue
            bad = next((i for i in range(k+1,m) if any(
                s[i][j] % s[k][k] for j in range(k+1,n))),None)
            if bad is None:
                break
            rowop(k,bad,1)
        if s[k][k] < 0:
            rowop(k,k,-2)
    check(mm(mm(u,a),v) == s,"Smith product")
    return u,s,v


def primitive(v):
    d = lcm(*(Q(x).denominator for x in v))
    w = [int(x*d) for x in v]
    g = gcd(*w)
    check(g > 0,"zero direction")
    return [x//g for x in w]


def kernel_row(matrix,n):
    """One nonzero integer vector in the right kernel, or None."""
    if not matrix:
        return eye(n)[0] if n else None
    a = []
    for row in matrix:
        d = lcm(*(Q(x).denominator for x in row))
        a.append([int(d*x) for x in row])
    _,s,v = smith(a)
    rank = sum(i < len(s) and s[i][i] != 0 for i in range(n))
    return [row[rank] for row in v] if rank < n else None
