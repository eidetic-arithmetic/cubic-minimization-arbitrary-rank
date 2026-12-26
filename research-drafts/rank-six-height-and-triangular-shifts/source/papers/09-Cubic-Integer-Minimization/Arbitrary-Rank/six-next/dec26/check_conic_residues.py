"""Check the gradient and the residue conditions of conic-residues.md."""

from sympy import Matrix, diff, expand, symbols


def check_conic():
    s, t, a, b, c = symbols("s t a b c")
    points = (s * (s + t), t * (s + t), -s * t)
    assert not expand(sum(points[i - 1] * points[i] for i in range(3)))
    x, y, z = symbols("x y z")
    norm = x**3 + y**3 + z**3 - 3 * x * y * z
    for variable in (x, y, z):
        assert not expand(diff(norm, variable).subs(y, -x - z)
                          - 3 * (x**2 + x * z + z**2))
    coordinates = ((s + t)**2, t**2, s**2)
    for i, coord in enumerate(coordinates):
        x, y = points[i], points[(i + 1) % 3]
        assert not expand(x**2 + x * y + y**2 - coord * sum(points))

    # A symmetric tensor with entries a,b,c contracts with det((s,t), -).
    contraction = Matrix([[-t, s, 0], [0, -t, s]])
    assert contraction * Matrix([s**2, s*t, t**2]) == Matrix([0, 0])
    constraints = []
    for i, (u, v) in enumerate(((1, -1), (1, 0), (0, 1))):
        assert points[i].subs({s: u, t: v}) == points[(i+1) % 3].subs({s: u, t: v}) == 0
        row = Matrix([[-v, u]])
        at_vertex = row * contraction.subs({s: u, t: v})
        assert (at_vertex * Matrix([a, b, c]))[0] == (a + 2*b + c, c, a)[i]
        constraints.append(row)
    for i in range(3):
        assert abs(Matrix.vstack(constraints[i-1], constraints[i]).det()) == 1
    print("Verified the conic gradient, double contractions and three pairs of constraints.")


if __name__ == "__main__":
    check_conic()
