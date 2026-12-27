"""Exact identities for the quotient phase argument. Requires SymPy."""
import sympy as s

h, x, z, y, v, w, g = X = s.symbols("h x z y v w g")
r, i, d, j, b, t = s.symbols("r i d j b t")
A, B, C, D = r + i, d + j, r - 2*i, d - 2*j
u, k, Y, Z = A+B, C+D, A-B, C-D
T = b - (u-k)/6


def norm(p, q, r):
    return p**3 + q**3 + r**3 - 3*p*q*r


def check_lift():
    J, K, L = x*z, y*v, w*g
    F = norm(h-3, x, z) + norm(z, w, v) + norm(v, y, h+3) - 27*h
    G = norm(h, w, g)
    M = h**3 - h*(J+K+L) - 9*h - 3*J + x*y*g + z*v*w + 3*K
    N = h*x*y - h*g**2 - x*v**2 - z**2*y + 2*z*v*g
    P = (J**2 + K**2 + L**2 - 2*(J*K + K*L + L*J) + 18*(h**2-J-K+L)
         + h*(3*J - 3*K + x*y*g + 2*z*v*w
              - (x**3 + 2*z**3 + y**3 + 2*v**3 + 2*w**3 + g**3)/3)
         - x**3 - z**3 + y**3 + v**3 + x*y*w**2 + x*v**2*g + z**2*y*g)
    R = -P/3 - 18
    assert s.cancel(M.subs(g, z*v/h) - (J-h*(h-3))*(K-h*(h+3))/h) == 0
    assert s.cancel(N.subs(g, z*v/h) - (h*x-z**2)*(h*y-v**2)/h) == 0
    point = [t**-2, t**-2 - 2 + t*r, t**-2 - 1 + t*i,
             t**-2 + 2 + t*d, t**-2 + 1 + t*j, t**-2 + t*b]
    point.append(point[2]*point[4]*t**2)
    labels = [(0, 0), (1, 0), (2, 0), (0, 1), (0, 2), (1, 1), (2, 2)]
    forms = (M, N, G, F-G+3*(M+N), 6*R)
    main = (A*B, C*D, 3*T**2+(u-k)**2/4, u**2+u*k+k**2,
            Y*(4*u+5*k-12*T) - Z*(u+2*k))
    for number, (form, leading) in enumerate(zip(forms, main)):
        for powers, _ in s.Poly(form, *X).terms():
            label = tuple(sum(e*v[j] for e, v in zip(powers, labels)) % 3
                          for j in range(2))
            if number == 1:
                assert label == (1, 1)
            elif number == 3:
                assert label in ((0, 0), (1, 1))
            else:
                assert label == (0, 0)
        residual = s.expand(form.xreplace(dict(zip(X, point))) - leading)
        assert s.Poly(residual, t).nth(0) == 0
    assert s.expand(point[-1] - t**-2 - (u-k)*t/3 + t**2
                    - (i-j)*t**3 - i*j*t**4) == 0


def check_curve():
    X, Y, om = s.symbols("X Y om")
    at_inf = [(4+5*om)**2, -12*(1-om)**2, (1+2*om)**2 * om**2]
    for j, f in enumerate(at_inf):
        for g in at_inf[:j]:
            assert s.rem(f-g, om**2+om+1, om) != 0
    form = X**2 + X*Y + Y**2
    assert s.expand(4*form - (X-Y)**2 - 3*(X+Y)**2) == 0
    assert s.expand(3*X**2 - 4*form + (X+2*Y)**2) == 0
    for i in (-1, 1):
        for j in (-1, 1):
            for k in (-1, 1):
                W = i*X*(4*X+5*Y-6*k*(X+Y)) - j*Y*(X+2*Y)
                constant = s.rem(W, form, X) == 0
                assert constant == (i == j and k == 1)


if __name__ == "__main__":
    check_lift()
    check_curve()
    print("2 quotient identities, 5 expansions and character checks, "
          "3 comparisons at infinity, 8 split signs")
