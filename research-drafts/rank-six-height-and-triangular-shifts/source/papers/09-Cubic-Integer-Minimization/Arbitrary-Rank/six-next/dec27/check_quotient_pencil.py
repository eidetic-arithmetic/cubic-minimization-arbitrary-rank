"""Exact checks for the full quadratic pencil. Requires SymPy."""
from collections import defaultdict
from itertools import combinations_with_replacement, product

import sympy as s

from check_quotient_phase import X, h, x, z, y, v, w, g, norm


def check_width():
    r, i, d, j, W, G, t = s.symbols("r i d j W G t")
    A, B, C, D = r+i, d+j, r-2*i, d-2*j
    u, k, Y, Z = A+B, C+D, A-B, C-D
    delta, T = G-i-j, W-G/2
    J, K, L = x*z, y*v, w*g
    c = h**3 - h*(J+K+L) - 9*h - 3*J + x*y*g + z*v*w + 3*K
    e = h*x*y - h*g**2 - x*v**2 - z**2*y + 2*z*v*g
    q = norm(h, w, g)
    F = norm(h-3, x, z) + norm(z, w, v) + norm(v, y, h+3) - 27*h
    P = (J**2 + K**2 + L**2 - 2*(J*K + K*L + L*J) + 18*(h**2-J-K+L)
         + h*(3*J - 3*K + x*y*g + 2*z*v*w
              - (x**3 + 2*z**3 + y**3 + 2*v**3 + 2*w**3 + g**3)/3)
         - x**3 - z**3 + y**3 + v**3 + x*y*w**2 + x*v**2*g + z**2*y*g)
    point = [t**-2, t**-2 - 2 + t*r, t**-2 - 1 + t*i, t**-2 + 2 + t*d,
             t**-2 + 1 + t*j, t**-2 + t*W, t**-2 + t*G]
    forms = (c, e, q, F-q+3*(c+e), -2*P-108)
    main = (A*B+delta*((2*u+k)/3-W), C*D-delta**2, 3*T**2+9*G**2/4,
            u**2+u*k+k**2+3*k*delta-6*delta**2,
            Y*(10*u-k-12*G-12*W)-Z*(u+2*k))
    for form, leading in zip(forms, main):
        residual = s.expand(form.xreplace(dict(zip(X, point))) - leading)
        assert s.Poly(residual, t).nth(0) == 0
    m = u+k+delta
    assert s.expand(m**2-4*main[3]/3+3*G**2-12*G*delta) == 0
    assert s.expand(4*main[0]+Y**2-(m+3*G)**2/4+(6*G+4*T)*delta) == 0


def check_pencil():
    # Multipliers a^i b^j omitted. Group all quadratic terms by character.
    labels = [(0, 0), (1, 0), (2, 0), (0, 1), (0, 2), (1, 1)]
    groups = defaultdict(list)
    shifts = [0, -2, -1, 2, 1, 0]
    for i, j in combinations_with_replacement(range(6), 2):
        key = tuple((a+b) % 3 for a, b in zip(labels[i], labels[j]))
        groups[key].append(shifts[i]+shifts[j])
    assert len(groups) == 9
    assert groups[2, 2] == [0, 0]
    for key in [(2, 1), (1, 2)]:
        assert len(set(groups[key])) == len(groups[key]) == 2
    assert sum(len(groups[key])-1 for key in labels) == 9

    r, i, d, j, W, t = s.symbols("r i d j W t")
    forms = (x*z-(h-3)*h, y*v-(h+3)*h, x*y-h*w, x**2-(h-3)*z,
             z**2-h*x, z*w-(h-3)*y, y**2-(h+3)*v, v**2-h*y,
             v*w-(h+3)*x, w**2-z*v)
    point = [t**-2, t**-2 - 2 + t*r, t**-2 - 1 + t*i, t**-2 + 2 + t*d,
             t**-2 + 1 + t*j, t**-2 + t*W]
    main = (r+i, d+j, r+d-W, 2*r-i, 2*i-r, i+W-d, 2*d-j, 2*j-d,
            j+W-r, 2*W-i-j)
    for form, leading in zip(forms, main):
        residual = s.expand(t*form.xreplace(dict(zip(X, point))) - leading)
        assert s.Poly(residual, t).nth(0) == 0
    assert s.expand((y*v-h*(h+3))*y-(y**2-(h+3)*v)*v
                    -(h+3)*(v**2-h*y)) == 0


def check_infinity():
    m, t, z = s.symbols("m t z")
    delta = z*t
    u, k, W = (m+3-4*delta)/2, (m-3+2*delta)/2, t+s.Rational(1, 2)
    Y2 = u**2 + 4*delta*((2*u+k)/3-W)
    Z2 = k**2-4*delta**2
    A, C = 10*u-k-12-12*W, u+2*k
    Q = s.expand(A**2*Y2-C**2*Z2)
    D = s.resultant(Q, m**2+3-12*delta, m)
    f = 6762*z**4+14872*z**3+7584*z**2+1872*z+192
    g = 1221*z**4+8868*z**3+10056*z**2+2424*z+864
    assert s.rem(D+2187*z*(z+2)*(t*f-g)/8, t**2+s.Rational(3, 4), t) == 0
    pol = s.Poly(s.cancel((3*f**2+4*g**2)/48), z, modulus=11)
    assert pol.degree() == 8 and pol.is_irreducible
    found = []
    for a, b, c in product((-1, 1), repeat=3):
        value = (b*u*A-c*k*C).subs({z: 0, t: a*m/2})
        if not s.rem(value, m**2+3, m):
            found.append((a, b, c))
    assert found == [(1, -1, -1), (1, 1, 1)]


def check_derivative():
    m = s.sqrt(-3)
    u, k, T, Y, Z = terms = s.symbols("u k T Y Z")
    delta, W = 1-(u-k)/3, T+s.Rational(1, 2)
    J = (2*u+k)/3-W
    c, e = (u**2-Y**2)/4+delta*J, (k**2-Z**2)/4-delta**2
    q = 3*T**2+s.Rational(9, 4)
    L = u**2+u*k+k**2+3*k*delta-6*delta**2-3*e
    R = (Y*(10*u-k-12-12*W)-Z*(u+2*k))/6
    u0, k0 = (m+3)/2, (m-3)/2
    point = dict(zip(terms, [u0, k0, m/2, u0, k0]))
    mat = s.Matrix([c, e, q, L, R]).jacobian(terms).subs(point)
    assert s.expand(mat.det().expand(complex=True)+243*(1+m)/8) == 0
    d = s.Matrix([delta, J]).jacobian(terms)*mat.inv()
    assert s.simplify(d[0, 1]+(9+5*m)/54) == 0
    assert s.simplify(d[1, 1]+(3+2*m)/27) == 0
    assert s.expand(u0*(3-m)/6-1) == 0


if __name__ == "__main__":
    check_width()
    check_pencil()
    check_infinity()
    check_derivative()
    print("5 free expansions, 10 quadratic directions, 1 resultant, "
          "irreducibility mod 11, 8 signs and the 5 by 5 Jacobian")
