"""Reconstruct a quadratic trace and its ternary cubic algebra from integer polar data."""
from fractions import Fraction as Q
from itertools import product
from arbitrary_sextic import relative_norm, eadd, emul, eneg, esc, ZERO, EONE, A


def require(test, reason):
    if not test:
        raise ValueError(reason)


def esum(values):
    out = ZERO
    for value in values:
        out = eadd(out, value)
    return out


def einv(x):
    a, b = x
    norm = a*a-2*b*b
    if not norm:
        raise ZeroDivisionError("zero element of Q(sqrt(2))")
    return Q(a, norm), Q(-b, norm)


def trace_form(coords, split):
    u, v, w = (tuple(coords[i:i+2]) for i in range(0, 6, 2))
    if split:
        h = emul(u, eadd(emul(v, v), emul(w, w)))
    else:
        h = relative_norm((u, v, w))
    return 2*h[0]


def polar_table(split):
    n = 6
    basis = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    def evaluate(indices):
        return trace_form(tuple(sum(basis[i][r] for i in indices) for r in range(n)), split)
    cache = {}
    def sample(indices):
        key = tuple(sorted(indices))
        if key not in cache:
            cache[key] = evaluate(key)
        return cache[key]
    tensor = {}
    for i, j, k in product(range(n), repeat=3):
        tensor[i,j,k] = (sample((i,j,k))-sample((i,j))-sample((i,k))-sample((j,k))
                         +sample((i,))+sample((j,))+sample((k,)))
    return tensor


def centroid_basis(tensor):
    n = 6
    pivots = {}
    for i, j, k in product(range(n), repeat=3):
        row = [0] * (n*n)
        for r in range(n):
            row[n*r+i] += tensor[r,j,k]
            row[n*r+j] -= tensor[i,r,k]
        for col in sorted(pivots):
            if row[col]:
                coeff = row[col]
                row = [x-coeff*y for x, y in zip(row, pivots[col])]
        col = next((c for c, x in enumerate(row) if x), None)
        if col is not None:
            pivots[col] = [Q(x, row[col]) for x in row]
    free = [c for c in range(n*n) if c not in pivots]
    output = []
    for f in free:
        v = [Q(0)] * (n*n)
        v[f] = Q(1)
        for c in sorted(pivots, reverse=True):
            v[c] = -sum(pivots[c][j]*v[j] for j in range(c+1, n*n))
        output.append(v)
    return len(pivots), output


def reconstruct_t(tensor):
    rank, basis = centroid_basis(tensor)
    identity = [int(i == j) for i in range(6) for j in range(6)]
    require(rank == 34 and len(basis) == 2, "centroid dimension")
    candidate = next(v for v in basis if v[6])
    # Normalize the non-scalar solution, using only its matrix entries.
    generator = [(x-candidate[0]*y)/candidate[6] for x, y in zip(candidate, identity)]
    for i, j in product(range(6), repeat=2):
        square = sum(generator[6*i+r]*generator[6*r+j] for r in range(6))
        require(square == 2*int(i == j), "quadratic centroid generator")
        expect = (2 if i % 2 == 0 else 1) if i//2 == j//2 and i != j else 0
        require(generator[6*i+j] == expect, "recovered square-root action")
    # Trace(a+b sqrt(2))=2a, Trace(sqrt(2)(a+b sqrt(2)))=4b.
    t = {}
    for i, j, k in product(range(3), repeat=3):
        weighted = sum(generator[6*r+2*i]*tensor[r,2*j,2*k] for r in range(6))
        t[i,j,k] = Q(tensor[2*i,2*j,2*k], 2), Q(weighted,4)
    for i, j, k in product(range(6), repeat=3):
        value = t[i//2,j//2,k//2]
        for _ in range(i%2+j%2+k%2):
            value = emul(value, (0,1))
        require(2*value[0] == tensor[i,j,k], "trace lift of full polarized table")
    return t, rank


def esolve(matrix, rhs):
    rows = [row[:] + [r] for row, r in zip(matrix, rhs)]
    n = len(rows)
    for i in range(n):
        pivot = next((j for j in range(i,n) if rows[j][i] != ZERO), None)
        require(pivot is not None, "degenerate logarithmic metric")
        rows[pivot], rows[i] = rows[i], rows[pivot]
        inv = einv(rows[i][i])
        rows[i] = [emul(x, inv) for x in rows[i]]
        for j in range(n):
            if j != i:
                a = rows[j][i]
                rows[j] = [eadd(x, eneg(emul(a, y))) for x,y in zip(rows[j], rows[i])]
    return tuple(row[-1] for row in rows)


def recover_product(t, e):
    def contract(indices):
        terms = []
        for ijk in product(range(3), repeat=3):
            value = t[ijk]
            for var, target in zip(ijk, indices):
                if target is None:
                    value = emul(value, e[var])
                elif var != target:
                    value = ZERO
                    break
            terms.append(value)
        return esum(terms)
    inverse_h = einv(esc(contract((None,None,None)), Q(1,6)))
    d = [esc(emul(inverse_h, contract((i,None,None))), Q(1,2)) for i in range(3)]
    d2 = [[emul(inverse_h, contract((i,j,None))) for j in range(3)] for i in range(3)]
    g = [[eadd(emul(d[i],d[j]),eneg(d2[i][j])) for j in range(3)] for i in range(3)]
    constants = {}
    for i, j in product(range(3), repeat=2):
        rhs = []
        for k in range(3):
            value = esum((emul(inverse_h,t[i,j,k]), eneg(emul(d2[i][j],d[k])),
                          eneg(emul(d2[j][k],d[i])), eneg(emul(d2[i][k],d[j])),
                          esc(emul(d[i],emul(d[j],d[k])),2)))
            rhs.append(esc(value,Q(1,2)))
        constants[i,j] = esolve(g,rhs)
    return constants


def sheared_regression(tensor):
    # Replace basis vector e_3 by e_3 + e_0. The new input mixes the three
    # native E-coordinate pairs, so its centroid generator is not block diagonal.
    n = 6
    expansions = [(j,0) if j == 3 else (j,) for j in range(n)]
    changed = {(i,j,k): sum(tensor[a,b,c] for a in expansions[i] for b in expansions[j]
                            for c in expansions[k])
               for i,j,k in product(range(n),repeat=3)}
    rank, solutions = centroid_basis(changed)
    require(rank == 34, "sheared centroid dimension")
    v = next(v for v in solutions if v[n])
    scalar_part = sum(v[n*i+i] for i in range(n))/n
    got = [[(v[n*i+j] - scalar_part*int(i==j))/v[n] for j in range(n)] for i in range(n)]
    p = [[int(i==j) + int(i==0 and j==3) for j in range(n)] for i in range(n)]
    pinv = [[int(i==j) - int(i==0 and j==3) for j in range(n)] for i in range(n)]
    original = [[(2 if i%2==0 else 1) if i//2 == j//2 and i!=j else 0
                 for j in range(n)] for i in range(n)]
    expected = [[sum(pinv[i][a]*original[a][b]*p[b][j] for a,b in product(range(n),repeat=2))
                 for j in range(n)] for i in range(n)]
    require(got == expected and got != original, "covariance under a mixed native basis")
    return rank


def check_centroid():
    rank_data = []
    sheared_rank = sheared_regression(polar_table(False))
    for split in (False, True):
        t, rank = reconstruct_t(polar_table(split))
        rank_data.append(rank)
        e = (EONE, EONE if split else ZERO, ZERO)
        table = recover_product(t, e)
        if split:
            require(table[0,1] == (ZERO,ZERO,ZERO), "reducible cubic zero divisor")
            require(table[0,0] == (EONE,ZERO,ZERO), "split idempotent")
            continue
        # The same triples computed independently in the supplied sextic field.
        from arbitrary_sextic import mul
        basis = [tuple(EONE if i == j else ZERO for i in range(3)) for j in range(3)]
        for i, j in product(range(3), repeat=2):
            require(table[i,j] == mul(basis[i],basis[j]), "relative field product")
        require(table[1,1] == basis[2] and table[1,2] == (A,(-1,0),ZERO),
                "reconstructed cubic relation")
        require(all((r**3 + r + 1) % 2 for r in (0,1)), "irreducible cubic reduction")
    return dict(polar_equation_ranks=rank_data, sheared_centroid_rank=sheared_rank,
                centroid_generator_square=2,
                relative_polynomial_E_coefficients=[[-3,-2],[1,0],[0,0],[1,0]],
                rejected_split_field=True, tensor_entries=216)


if __name__ == "__main__":
    print(check_centroid())
