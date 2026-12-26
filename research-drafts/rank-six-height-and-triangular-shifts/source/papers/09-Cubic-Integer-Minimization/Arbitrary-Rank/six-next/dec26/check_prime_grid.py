"""Scaling and pairing checks for prime-grid.md."""
from fractions import Fraction as F

from sympy import Matrix, eye, simplify, symbols


def scales():
    n, j, beta, t = symbols('n j beta t')
    e = (n-1)*beta-1
    ej = (j-1)*beta-1
    # rho = M**t
    h = 1+n/e+t
    width = 1-beta*(n/e+t)
    assert simplify(h+(n-1)*width + t*e) == 0
    assert simplify(h+(j-1)*width - ((n-j)*(1+beta)/e - t*ej)) == 0
    assert simplify(j/ej-n/e - (n-j)*(1+beta)/(e*ej)) == 0
    size, power = 6, F(1,2)
    extra = (size-1)*power-1
    cap1 = 1/((2*size+3)*extra)
    cap2 = (1+power)/((2*size-1)*extra*extra)
    assert cap1 == F(2,45) and cap2 == F(2,33)
    assert size/extra == 4
    print('scales and caps:', cap1,cap2)


def pairing():
    H, E, M = symbols('H E M',nonzero=True)
    p = Matrix(symbols('p1:6'))
    a = Matrix(symbols('a1:6'))
    primal = Matrix.diag(1/M,1/H,*([1/E]*5))
    primal[2:,0],primal[2:,1] = -a/E,-p/E
    dual = Matrix.diag(M,H,*([E]*5))
    dual[0,2:],dual[1,2:] = M*a.T,H*p.T
    assert primal.T*dual == eye(7)
    assert primal.det() == 1/(M*H*E**5)
    print('full dual paired')


if __name__ == '__main__':
    scales()
    pairing()
