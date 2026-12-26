"""Algebraic identities in residue.md. No height assertion is tested."""
from sympy import symbols, expand


def verify():
    U, V, W, A, e, L, y, z = symbols("U V W A e L y z")
    G, D = A*(L+e), W**2-U*V
    J = 3*U*V*W-W**3
    C, F = A**2*U**3 + V**3 + A*J, 2*A**2*U**3 + A*J
    E = C*L**2+e*F*L+A**2*e**2*U**3-D**2
    Y, Z = L*W*V+G*U**2, G*W*U+L*V**2
    images = {U: y**2-L*z, V: z**2-G*y, W: y*z-L*G}
    for expr in (E, y*D-Y, z*D-Z):
        assert expand(expr.subs(images)) == 0
    assert expand((e*F)**2 - 4*C*(A**2*e**2*U**3-D**2)
                  - D**2*(4*C+A**2*e**2*(W**2-4*U*V))) == 0
    for expr in (Y**2-L*D*Z-U*D**2-U*E, Z**2-G*D*Y-V*D**2-V*E,
                 Y*Z-(L*G+W)*D**2-W*E):
        assert expand(expr) == 0
    r, s, f, g = symbols("r s f g")
    u = (r+f)**2-(2*r-s)*(s+g)
    v = (s+g)**2-(2*s-r)*(r+f)
    w = (r+f)*(s+g)-(2*r-s)*(2*s-r)
    assert expand(v+u-w-3*(r-s)*(f-g)-f**2-g**2+f*g) == 0
    print("Forward, discriminant, converse and archimedean identities passed.")


if __name__ == "__main__":
    verify()
