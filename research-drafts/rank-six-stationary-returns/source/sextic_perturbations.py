"""Exact translation and shared-wall regressions in the nonsynchronized sextic."""
from fractions import Fraction as F
from itertools import product
from math import comb

from arbitrary_sextic import A, EONE, ONE, ZERO, eadd, emul, eneg, esign, mul, relative_norm


def _field(v):
    return tuple((v[j], v[j + 1]) for j in (0, 2, 4))


def _vadd(x, y, k=1):
    return tuple(a + k * b for a, b in zip(x, y))


def _lin(row, v):
    return sum(a * b for a, b in zip(row, v))


def _trace(x):
    # tr(z)=0 and tr(z²)=-2 relative to E; tr_E(a+b sqrt(2))=2a.
    return 6 * x[0][0] - 4 * x[2][0]


def _g(v):
    return 2 * relative_norm(_field(v))[0]


def _columns(v):
    a, b, c = _field(v)
    # Native matrix for multiplication by a+bz+cz², using z³=B-z.
    return ((a, b, c), (emul(A, c), eadd(a, eneg(c)), b),
            (emul(A, b), eadd(emul(A, c), eneg(b)), eadd(a, eneg(c))))


def _det_trace(cols):
    x, y, z = cols
    value = ZERO
    for i in range(3):
        cofactor = eadd(emul(y[(i+1)%3], z[(i+2)%3]),
                        eneg(emul(y[(i+2)%3], z[(i+1)%3])))
        value = eadd(value, emul(x[i], cofactor))
    return 2 * value[0]


def _polar(vcols, dcols, replaced):
    return sum(_det_trace(tuple(dcols[i] if mask & (1 << i) else vcols[i]
                                for i in range(3)))
               for mask in range(8) if mask.bit_count() == replaced)


def _encode(x):
    q = F(x)
    return [q.numerator, q.denominator]


def check_sextic_perturbations():
    basis = [tuple(int(i == j) for j in range(6)) for i in range(6)]
    sqrt2 = ((0, 1), ZERO, ZERO)
    slope = ((0, -2), EONE, ZERO)   # z-2 sqrt(2)
    ell, mean, affine = [[_trace(mul(lam, _field(e))) for e in basis]
                         for lam in (sqrt2, ONE, slope)]
    if ell != [0, 12, 0, 0, 0, -8] or mean != [6, 0, 0, 0, -4, 0]:
        raise ValueError("incorrect native trace rows")
    # z_+<5/3 and z_->1/8. Thus the two real readings of slope have
    # signs -,+, opposite to the signs +,- for sqrt(2).
    if not (esign((F(5,3), -2)) < 0 and esign((F(1,8), 2)) > 0):
        raise ValueError("affine trace has wrong signs on the real axes")

    shift = tuple(F(c, 2) for c in (1, -1, 2, 1, -1, 1))
    dcols, gd = _columns(shift), _g(shift)
    second = [_polar(_columns(e), dcols, 2) for e in basis]
    c = F(5, 7)
    ed, md = (_lin(row, shift) for row in (ell, mean))
    def quadratic(kind, x):
        e = _lin(ell, x)
        return e * (_lin(mean, x) if kind == 'simple' else e)
    def cross(kind, x):
        return (md * _lin(ell, x) + ed * _lin(mean, x) if kind == 'simple'
                else 2 * ed * _lin(ell, x))

    # For y=x+d, the expansion G(x)+D_dG(x) becomes
    # G(y)-[t²]G(y+td)+2G(d). The determinant polarization above is
    # computed independently from the norm evaluator used for the scores.
    # Nodes |x|_1<=3 in the nonnegative orthant are unisolvent for total
    # degree at most three by triangularity in the Newton binomial basis.
    nodes = [x for x in product(range(4), repeat=6) if sum(x) <= 3]
    if len(nodes) != comb(9, 3):
        raise ValueError("incomplete degree-three interpolation")
    summaries = {}
    for kind in ('simple', 'double'):
        # Prescribe the post-translation affine part in the double case.
        native_linear = affine if kind == 'simple' else [
            a + s + cross(kind, e) for a, s, e in zip(affine, second, basis)]
        linear = [a - s - cross(kind, e) for a, s, e in zip(native_linear, second, basis)]
        constant = 2 * gd + quadratic(kind, shift) - _lin(native_linear, shift) + c
        if kind == 'double' and linear != affine:
            raise ValueError('double-root affine reading no longer has the prescribed signs')
        for x in nodes:
            y = _vadd(x, shift)
            first = _polar(_columns(x), dcols, 1)
            if (2*first != _g(_vadd(x, shift)) - _g(_vadd(x, shift, -1)) - 2*gd
                    or _polar(_columns(x), dcols, 2) != _lin(second, x)):
                raise ValueError("norm derivative or mixed polarization changed")
            native = _g(x) + first + quadratic(kind, x) + _lin(native_linear, x) + c
            translated = _g(y) + quadratic(kind, y) + _lin(linear, y) + constant
            if native != translated:
                raise ValueError("translated lower terms change native cubic")
        # An explicit native mixed coefficient separates these fixtures
        # from a diagonal-square or uncoupled-coordinate surrogate.
        j, k = (0, 1) if kind == 'simple' else (1, 5)
        mixed = quadratic(kind, _vadd(basis[j], basis[k])) - quadratic(kind, basis[j]) - quadratic(kind, basis[k])
        if mixed != (72 if kind == 'simple' else -192):
            raise ValueError("native quadratic cross coefficient dropped")
        summaries[kind] = {'affine_row': [_encode(a) for a in linear],
                           'constant': _encode(constant), 'mixed_coefficient': mixed}

    # For the +,- stationary plane (R,1), the original lower wall ell
    # has row sqrt(2)(R-1), the mean has R+1. Write polynomials in R-1:
    # the simple kernel is sqrt(2)(R-1)(2+R-1), the double one is
    # 2(R-1)^2. Nonnegative coefficients give the sign on all R>=1.
    def stationary_row(lam):
        a, b = lam[0]
        if lam[1:] != (ZERO, ZERO):
            raise ValueError('expected coefficients in the quadratic base field')
        plus, minus = (a,b), (a,-b)
        return plus, eadd(plus,minus)
    e1, e0 = stationary_row(sqrt2)
    m1, m0 = stationary_row(ONE)
    simple = (emul(e0, m0), eadd(emul(e0, m1), emul(e1, m0)), emul(e1, m1))
    double = (emul(e0, e0), eadd(emul(e0, e1), emul(e1, e0)), emul(e1,e1))
    if (simple != (ZERO, (0, 2), (0, 1)) or double != (ZERO, ZERO, (2, 0))
            or any(esign(t)<0 for t in simple+double)):
        raise ValueError("invalid wall-root multiplicity or positivity interval")

    # Native x=x0+3k. With Y=2y the precise preserved coset is
    # Y=2x0+2d mod 6. Shared walls 4<=ell(x)<=8 force equality on it.
    x0 = (1, 1, 0, 1, 1, 1)
    D = tuple(int(2*t) for t in shift)
    residue = tuple((2*a+b)%6 for a,b in zip(x0,D))
    low, high = (2*b+_lin(ell,D) for b in (4,8))
    if (low, high) != (-12,-4) or _lin(ell,x0) != 4:
        raise ValueError("translated shared wall offsets are incorrect")
    def lift(x):
        return tuple(2*a+b for a,b in zip(x,D))
    def admissible(y):
        return all(a%6==b for a,b in zip(y,residue))
    kernel = [tuple(3*t for t in basis[j]) for j in (0,2,3,4)]
    kernel.append((0,6,0,0,0,9))
    if not all(_lin(ell,k)==0 and admissible(lift(_vadd(x0,k))) for k in kernel):
        raise ValueError("rank-five slice left the wall or its lattice coset")
    # 3 b0-2 b2=1 on the original wall; writing x=x0+3k yields
    # 3 k_b0=2 k_b2, i.e. (k_b0,k_b2)=(2s,3s) exactly.
    for a,b in product(range(-8,9), repeat=2):
        if (3*a==2*b) != (a%2==0 and b==3*(a//2)):
            raise ValueError("native rank-five Smith parameterization failed")
        x = _vadd(_vadd(x0,basis[1],3*a),basis[5],3*b)
        y = lift(x)
        if not admissible(y) or ((4<=_lin(ell,x)<=8) != (low<=_lin(ell,y)<=high)):
            raise ValueError("native or translated wall accepts a different point")
        if (low<=_lin(ell,y)<=high) != (3*a==2*b):
            raise ValueError("shared upper/lower walls failed to force the equality slice")
    # At R=1 the stationary leading reading of the post-translation
    # affine row is z_++z_->0, even though the finite native value at
    # y=1 on the m=1 shell is exactly zero. Keep singleton tests native.
    if (F(8,5)+F(1,8) != F(69,40) or F(5,3)+F(1,5) != F(28,15)
            or relative_norm(ONE) != EONE or _lin(ell,basis[0]) != 0
            or _lin(affine,basis[0]) != 0 or _g(basis[0]) != 2):
        raise ValueError("singleton m=1 reading does not match the field or exact rows")
    # The equalizer is Q in this field. Every rational singleton point
    # has zero second coordinate, whereas the scaled coset requires 1 mod 6.
    if residue[1] != 1 or admissible(tuple(2*t for t in basis[0])):
        raise ValueError("singleton coset was silently enlarged")
    y0 = lift(x0)
    if (not low<=_lin(ell,y0)<=high or 8<=_lin(ell,y0)<=16
            or admissible(_vadd(y0,basis[0],2))):
        raise ValueError("lost offset or relaxed the translated coset")

    return {'interpolation_nodes_per_identity':len(nodes), 'original_trace_rows':[ell,mean,affine],
            'translation_twice':list(D), 'quadratic_models':summaries,
            'stationary_coefficients_at_one':{'simple':[list(t) for t in simple],
                                              'double':[list(t) for t in double]},
            'scaled_coset_mod_6':list(residue), 'scaled_shared_wall':[low,high],
            'shared_wall_rank':len(kernel), 'native_grid_pairs_checked':17**2,
            'm_one_ratio_one':{'G':2, 'affine_at_one':0, 'in_scaled_coset':False,
                               'stationary_affine_bracket':[[69,40],[28,15]]}}


if __name__ == '__main__':
    import json
    print(json.dumps(check_sextic_perturbations(), indent=2))
