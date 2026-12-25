from itertools import product


def _det(z):
    a,b,c,p,q,r = z
    return a*b*c + 2*p*q*r - a*r*r - b*q*q - c*p*p


def _shift(z,v,k):
    return tuple(x+k*y for x,y in zip(z,v))


def curvature_slice_checks():
    units = [tuple(int(i==j) for j in range(6)) for i in range(6)]
    directions = [*units, (1,1,1,0,0,0)]
    for z in product(range(-1,2), repeat=6):
        differences = [_det(_shift(z,v,1))+_det(_shift(z,v,-1))-2*_det(z)
                       for v in directions]
        if sum(differences) != 0:
            raise ValueError("determinant curvature trace mismatch")
        if differences[3] != -2*z[2]:
            raise ValueError("determinant off-diagonal direction mismatch")

    centre = (1,1,1,0,0,0)
    def score(z):
        return _det(z) + 100*sum((x-y)**2 for x,y in zip(z,centre))
    low = min((score(z),z) for z in product(range(-2,3), repeat=6))
    if low != (1,centre):
        raise ValueError("determinant penalized minimizer mismatch")
    curvatures = [score(_shift(centre,v,1))+score(_shift(centre,v,-1))-2*low[0]
                  for v in directions]
    # Hessian of the penalty equals 200 I and the trace of I+ww^T equals 9.
    if min(curvatures) < 0 or sum(curvatures) != 1800 or curvatures[3] != 198:
        raise ValueError("positive weighted curvature bound mismatch")
    return {"determinant_points":3**6, "penalized_points":5**6,
            "minimizer":list(centre), "curvature_bound":sum(curvatures),
            "curvature_reading":curvatures[3]}


if __name__ == "__main__":
    print(curvature_slice_checks())
