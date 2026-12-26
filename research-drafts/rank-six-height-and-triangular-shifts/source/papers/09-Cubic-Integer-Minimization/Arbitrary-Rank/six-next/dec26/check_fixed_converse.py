"""Exact checks for fixed-converse.md."""
from sympy import Rational as F, expand, factor, hessian, symbols

n, X, Z, Y, V, W = symbols("n X Z Y V W")
t = n-F(1, 2)
Da, Db, J = X*Z-2*t*(n-1), Y*V-3*t*n, X*Y-t*W
assert expand(Da*Db-J*Z*V-t*(Z*V*W-3*n*X*Z-2*(n-1)*Y*V+6*t*n*(n-1))) == 0

r, s, d, e, x = symbols("r s d e x")
w = r+d
q = 3*(r**2+s**2-r*s+d**2+e**2-d*e+s**2+w**2+e**2-s*w-s*e-w*e)
E = hessian(6*(r+s)*(d+e), (r, s, d, e))
B = hessian(q, (r, s, d, e))
assert B.is_positive_definite
char = (B.inv()*E).charpoly(x).as_expr()
assert expand(char-x**2*(x+2)*(x-F(10, 3))) == 0
print("Identity passed, characteristic polynomial:", factor(char))
