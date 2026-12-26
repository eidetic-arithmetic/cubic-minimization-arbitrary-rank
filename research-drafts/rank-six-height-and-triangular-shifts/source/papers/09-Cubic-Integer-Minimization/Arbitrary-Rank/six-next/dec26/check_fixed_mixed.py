"""Exact checks for fixed-mixed.md."""
from sympy import Rational as F, expand, factor, hessian, symbols


def check():
    u, v, P, Q, Y, W, R = symbols('u v P Q Y W R')
    X, Z, n = u*P, v*Q, u*Q+1
    rel = P*v-2*Q*u-1
    U = X**2-(n-1)*Z
    J = X*Y-(n-F(1, 2))*W
    C, j = u*P**2-v*Q**2, 2*u*Y-v*W
    assert expand(U-u*C) == 0
    assert expand(2*J-P*j-rel*W) == 0
    assert expand(2*u*(Y+j*Q)-v*(W+j*P)+j*rel) == 0

    r, d, e, w, x = symbols('r d e w x')
    s = -r
    q = 3*(r**2+s**2-r*s+d**2+e**2-d*e+s**2+w**2+e**2-s*w-s*e-w*e)
    E = hessian(r*(r+d-w), (r, d, e, w))
    B = hessian(q, (r, d, e, w))
    assert B.is_positive_definite
    char = (B.inv()*E).charpoly(x).as_expr()
    assert expand(char-x**2*(x+F(2, 27))*(x-F(2, 9))) == 0
    print("Characteristic polynomial:", factor(char))
    assert 12 * F(5, 18)**3 < 1
    assert 12 * F(5, 6)**3 < 8
    assert 12 * F(23, 54)**3 < 1
    print("Integral product, parametrization and three strict margins passed.")


if __name__ == "__main__":
    check()
