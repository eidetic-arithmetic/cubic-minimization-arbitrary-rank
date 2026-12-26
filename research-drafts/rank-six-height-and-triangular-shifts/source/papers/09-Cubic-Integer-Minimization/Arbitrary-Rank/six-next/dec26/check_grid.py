"""Finite checks for grid.md. Run with python3 -B check_grid.py."""
from fractions import Fraction as F
from itertools import product
from math import gcd
from sympy import Matrix, Rational, eye, factorint, mobius, symbols, simplify


def scales():
    n, j, beta = symbols('n j beta')
    e = (n - 1)*beta - 1
    ej = (j - 1)*beta - 1
    assert simplify(j - (n+1)*ej/e - ((n+1-2*j)*beta+n+1-j)/e) == 0
    assert simplify(j-1 - (n-1)*ej/e - (n-j)/e) == 0
    assert simplify(((n+1-2*j)*beta+n+1-j).subs(beta,Rational(1,2))
                    - (3*(n+1)-4*j)/2) == 0
    for size in range(4, 40):
        for rank in range(4, size+1):
            active = F(2*rank,rank-3) < F(2*size+2,size-3)
            assert active == (4*rank > 3*(size+1))
            if size <= 7:
                assert active == (rank == size)


def dual():
    p = Matrix(symbols('p1:6'))
    a = Matrix(symbols('a1:6'))
    H, M, E = symbols('H M E', nonzero=True)
    transform = Matrix.diag(1/M, 1/H, *([1/E]*5))
    transform[2:,0], transform[2:,1] = -a/E, -p/E
    test = Matrix.diag(M,H,*([E]*5))
    test[0,2:], test[1,2:] = M*a.T, H*p.T
    assert transform.T*test == eye(7)


def primitive():
    for n in (2, 3):
        for m in range(1, 13):
            count = sum(gcd(m, *coords) == 1 for coords in product(range(m), repeat=n))
            assert count == sum(mobius(q)*(m//q)**n for q in range(1,m+1) if m%q == 0)
            jordan = F(m**n)
            for prime in factorint(m):
                jordan *= 1 - F(1,prime**n)
            assert count == jordan
            for Q in range(2, 6):
                for r in product(range(Q),repeat=n):
                    if gcd(m,Q,*r) > 1:
                        continue
                    count = sum(gcd(m,*(a+Q*b for a,b in zip(r,v))) == 1
                                for v in product(range(m),repeat=n))
                    assert count == sum(mobius(q)*(m//q)**n for q in range(1,m+1)
                                        if m%q == 0 and gcd(q,Q) == 1)


if __name__ == '__main__':
    scales()
    dual()
    primitive()
    print('grid checks passed')
