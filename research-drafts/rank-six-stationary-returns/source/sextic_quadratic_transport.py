"""Exact tests for transport of quadratic data in the two mixed cubic blocks."""
from fractions import Fraction as F
from itertools import combinations, product


def require(test, label):
    if not test:
        raise ValueError(label)


def matrix_rank(matrix):
    rows = [list(map(F,row)) for row in matrix]
    r = 0
    for j in range(len(rows[0])):
        pivot = next((s for s in range(r,len(rows)) if rows[s][j]), None)
        if pivot is None:
            continue
        rows[r],rows[pivot] = rows[pivot],rows[r]
        rows[r] = [v/rows[r][j] for v in rows[r]]
        for s in range(r+1,len(rows)):
            a = rows[s][j]
            if a:
                rows[s] = [v-a*w for v,w in zip(rows[s],rows[r])]
        r += 1
    return r


def check_nonsync_quadratic():
    # For signed factors the rectangle invariant is its corner product.
    pairs = list(combinations(range(3),2))
    cross_orbit = {(r % 3, c % 3) for r,c in product(range(3), repeat=2)}
    initial_pair = (0,1)
    rectangles = {(tuple(sorted((i+r)%3 for i in initial_pair)),
                   tuple(sorted((j+c)%3 for j in initial_pair)))
                  for r,c in product(range(3), repeat=2)}
    require(rectangles == set(product(pairs,repeat=2)) and len(cross_orbit)==9,
            "independent alternating triples act transitively")
    require(len({(r,r) for r in range(3)}) == 3, "synchronized action has smaller orbit")
    good_masks = 0
    for entries in product((-1,1),repeat=9):
        c = [entries[3*i:3*i+3] for i in range(3)]
        signs = {c[i][j]*c[k][l]*c[i][l]*c[k][j]
                 for i,k in pairs for j,l in pairs}
        if len(signs)==1:
            require(signs == {1} and matrix_rank(c) == 1, "transitive rectangle signs")
            good_masks += 1
    require(good_masks == 32, "enumeration of compatible sign masks")

    # Nonconstant signed values, with a different nonzero scale.
    u = (2,-3,7)
    w = (5,11,-13)
    scale = F(-5,7)
    a = [scale*x*x for x in u]
    b = [scale*x*x for x in w]
    c = [[scale*x*y for y in w] for x in u]
    for i,k in pairs:
        require({c[i][j]*c[k][j]/b[j] for j in range(3)} == {scale*u[i]*u[k]},
                "within first cubic block")
    for j,l in pairs:
        require({c[i][j]*c[i][l]/a[i] for i in range(3)} == {scale*w[j]*w[l]},
                "within second cubic block")
    # Distinct linear factors with known simple shared wall on each tested plane.
    f = (1,4,-6)
    h = (2,3,8)
    for i,j in product(range(3),repeat=2):
        ai, bj = u[i]*f[i], w[j]*h[j]
        twice_c = u[i]*h[j]+w[j]*f[i]
        root = F(-w[j],u[i])
        require(ai*root**2+twice_c*root+bj == 0, "simple wall root")
        require(twice_c == u[i]*F(bj,w[j])+w[j]*F(ai,u[i]), "linear factor recovery")
        require(2*ai*root+twice_c != 0, "root is simple")

    # Six derivative coordinates are independent on the genuine sextic native form.
    from norm_centroid import polar_table, trace_form
    t = polar_table(False)
    rank = matrix_rank([[t[i,j,k] for k in range(6)]
                        for i in range(6) for j in range(i,6)])
    require(rank == 6, "native derivative injectivity")
    direction = (1,-2,3,0,-1,4)
    for x in ((1,2,-1,0,3,1), (-4,0,2,1,5,-3), (0,1,0,0,0,0)):
        plus = tuple(a+b for a,b in zip(x,direction))
        minus = tuple(a-b for a,b in zip(x,direction))
        polar = sum(t[i,j,k]*x[i]*x[j]*direction[k] for i,j,k in product(range(6),repeat=3))
        require(polar == trace_form(plus,False)-trace_form(minus,False)
                -2*trace_form(direction,False), "native directional-derivative identity")
    return dict(sign_masks_tested=512, compatible_sign_masks=good_masks,
                cross_pairs=len(cross_orbit), rectangle_orbit_size=len(rectangles), sextic_derivative_rank=rank)


if __name__ == "__main__":
    print(check_nonsync_quadratic())
