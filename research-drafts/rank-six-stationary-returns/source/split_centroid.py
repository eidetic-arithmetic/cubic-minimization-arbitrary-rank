"""A split centroid with two real cubic fields and shared rational walls."""
from itertools import product
from norm_centroid import centroid_basis


def cubic_norm(coords, d):
    x, y, z = coords
    return x**3 + d*y**3 + d*d*z**3 - 3*d*x*y*z


def score(point):
    a, b = point[:3], point[3:]
    return cubic_norm((a[0]+1, *a[1:]), 2) + cubic_norm(b, 3) + (a[1]-b[1])**2


def shared_walls(point):
    a, b = point[:3], point[3:]
    return min(point) >= 0 and sum(a) <= 2*sum(b) and sum(b) <= 2*sum(a)


def check_split_centroid():
    # D^3(x^3+d*y^3+d^2*z^3-3*d*x*y*z) in each rational triple.
    tensor = {}
    for i,j,k in product(range(6), repeat=3):
        entry = 0
        if i//3 == j//3 == k//3:
            d = (2,3)[i//3]
            if i == j == k:
                entry = 6*d**(i%3)
            elif len({i,j,k}) == 3:
                entry = -3*d
        tensor[i,j,k] = entry
    rank, basis = centroid_basis(tensor)
    projections = {tuple(int(i==j and i//3==b) for i,j in product(range(6), repeat=2))
                   for b in (0,1)}
    if rank != 34 or set(map(tuple,basis)) != projections:
        raise ValueError("the two rational centroid idempotents were not recovered")
    for n in range(17):
        point = (0,n,n,0,n,n)
        leading = cubic_norm(point[:3],2) + cubic_norm(point[3:],3)
        if not shared_walls(point) or score(point)-leading != 1-6*n*n:
            raise ValueError("quadratic drift on the comparable native ray")
    accepted = [list(x) for x in product(range(4), repeat=6)
                if shared_walls(x) and score(x) <= 1]
    if accepted != [[0]*6]:
        raise ValueError("split two-norm threshold at one")
    return {"centroid_rank": rank, "projector_dimensions":[3,3],
            "tested_box_points":4**6, "accepted_at_one":accepted,
            "lower_drift_quadratic_coefficient":-6}
