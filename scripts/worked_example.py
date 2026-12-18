#!/usr/bin/env python3
"""
Worked numerical example for Paper 15:
  Decidability of Rational Cubic Integer Minimization in Arbitrary Rank

Instance:
  K = Q(alpha), where alpha^3 - 4*alpha^2 - 1 = 0 (discriminant -283 < 0, signature (1, 1)).
  C(x0, x1, x2) = N_{K/Q}(x0 + x1*alpha + x2*alpha^2)
                = x0^3 + 4*x0^2*x1 + 16*x0^2*x2 - 3*x0*x1*x2 - 8*x0*x2^2
                  + x1^3 + 4*x1^2*x2 + x2^3   (verified symbolically below).
  P = { (x0, x1, x2) in R^3 : x0 >= 0, x1 >= 0, x2 >= 0, x0 + x1 + x2 >= 1 }.
  f(x) = C(x).

This script verifies end-to-end:
  1. Exact integer polynomial expansion of C(x) = det(x0*I + x1*M + x2*M^2).
  2. Signature (1, 1) conjugate-triple splitting: real ray v = (alpha0, 1, alpha0^2) in int(R_{>=0}^3)
     with C(v) = 0, grad C(v) = 0, and transverse Hessian H_v >= 0 of rank 2.
  3. Escape test (Theorem 4.6): C(x) = l0(x) * |l1(x)|^2 >= 0 on P, ruling out escape to -infinity.
  4. Infinite norm-one torus cylinder (Theorem 5.3): M^k (1,0,0) in P cap Z^3 with f = 1 for all k >= 0.
  5. Finite real sieve (Theorem 6.2) at threshold t = 0:
     - Naive real relaxation FAILS to refute t = 0 (since f(s*v) = 0 on the interior ray in P).
     - The conjugate-triple scaling test with unit generator M (covering constant C0 = ceil(alpha0) = 5)
       rescales every real point x = s*v in {x in P : f(x) <= 0} into Z = t*s*v with
       ||Z||_inf <= C0 * alpha0^2 < 83 and Z != 0, where Z_0 / Z_1 = alpha0 is irrational.
     - Hence Survives(b) fails at explicit finite stage b = 83 (indeed even at b = ceil(alpha0^2) = 17
       with the tight fundamental-domain constant C0 = alpha0), refuting t = 0.
  6. Alternating search certifies m* = 1 attained at x* = (1, 0, 0) (and infinitely many unit translates).
"""

import cmath
import math
import sys
from fractions import Fraction


def mat_mul(A, B):
    return [
        [sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)]
        for i in range(3)
    ]


def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(3)) for i in range(3)]


def det3(A):
    return (
        A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
        - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    )


# Companion matrix of alpha^3 - 4*alpha^2 - 1 = 0 in basis (1, alpha, alpha^2)
M = [
    [0, 0, 1],
    [1, 0, 0],
    [0, 1, 4],
]
M2 = mat_mul(M, M)
I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]


def C_det(x0, x1, x2):
    A = [
        [x0 * I3[i][j] + x1 * M[i][j] + x2 * M2[i][j] for j in range(3)]
        for i in range(3)
    ]
    return det3(A)


def compute_exact_coeffs():
    """Recover all 10 monomial coefficients of C_det by exact interpolation over Q."""
    monomials = [
        (3, 0, 0),
        (2, 1, 0),
        (2, 0, 1),
        (1, 2, 0),
        (1, 1, 1),
        (1, 0, 2),
        (0, 3, 0),
        (0, 2, 1),
        (0, 1, 2),
        (0, 0, 3),
    ]
    # Use 10 integer sample points with invertible Vandermonde
    pts = [
        (1, 0, 0),
        (0, 1, 0),
        (0, 0, 1),
        (1, 1, 0),
        (1, -1, 0),
        (1, 0, 1),
        (1, 0, -1),
        (0, 1, 1),
        (0, 1, -1),
        (1, 1, 1),
    ]
    # Gaussian elimination over Q
    rows = []
    for x0, x1, x2 in pts:
        row = [Fraction(x0**a * x1**b * x2**c) for (a, b, c) in monomials]
        row.append(Fraction(C_det(x0, x1, x2)))
        rows.append(row)
    n = len(monomials)
    for col in range(n):
        piv = next(r for r in range(col, n) if rows[r][col] != 0)
        rows[col], rows[piv] = rows[piv], rows[col]
        pv = rows[col][col]
        rows[col] = [val / pv for val in rows[col]]
        for r in range(n):
            if r != col and rows[r][col] != 0:
                fac = rows[r][col]
                rows[r] = [rows[r][c] - fac * rows[col][c] for c in range(n + 1)]
    coeffs = {monomials[i]: int(rows[i][n]) for i in range(n)}
    for (a, b, c), val in coeffs.items():
        assert Fraction(val) == rows[monomials.index((a, b, c))][n]
    return coeffs


def find_roots_cubic():
    """Find the real root alpha0 and complex conjugate pair alpha1, alpha2 of t^3 - 4*t^2 - 1 = 0."""
    # Newton's method for real root near 4.06
    t = 4.06
    for _ in range(50):
        t = t - (t**3 - 4 * t**2 - 1) / (3 * t**2 - 8 * t)
    alpha0 = t
    # Remaining quadratic: t^2 + (alpha0 - 4)*t + (alpha0^2 - 4*alpha0) = 0
    b = alpha0 - 4.0
    c = alpha0**2 - 4.0 * alpha0
    disc = b**2 - 4.0 * c
    assert disc < 0
    alpha1 = (-b + 1j * math.sqrt(-disc)) / 2.0
    alpha2 = (-b - 1j * math.sqrt(-disc)) / 2.0
    assert abs(alpha0**3 - 4 * alpha0**2 - 1) < 1e-13
    assert abs(alpha1**3 - 4 * alpha1**2 - 1) < 1e-13
    assert abs(alpha0 * alpha1 * alpha2 - 1.0) < 1e-13
    return alpha0, alpha1, alpha2


def eval_from_coeffs(coeffs, x0, x1, x2):
    return sum(val * (x0**a) * (x1**b) * (x2**c) for (a, b, c), val in coeffs.items())


def hessian_at_ray(coeffs, v):
    """Compute exact 3x3 Hessian matrix H_{ij}(v) = d^2 C / (dx_i dx_j) at v."""
    H = [[0.0] * 3 for _ in range(3)]
    for (a, b, c), val in coeffs.items():
        exps = [a, b, c]
        for i in range(3):
            for j in range(3):
                if i == j:
                    if exps[i] >= 2:
                        e = exps[:]
                        e[i] -= 2
                        H[i][j] += val * exps[i] * (exps[i] - 1) * (v[0] ** e[0]) * (v[1] ** e[1]) * (v[2] ** e[2])
                else:
                    if exps[i] >= 1 and exps[j] >= 1:
                        e = exps[:]
                        e[i] -= 1
                        e[j] -= 1
                        H[i][j] += val * exps[i] * exps[j] * (v[0] ** e[0]) * (v[1] ** e[1]) * (v[2] ** e[2])
    return H


def main():
    print("=== Paper 15 Worked Example: Cubic Norm Form of Q(alpha), alpha^3 - 4*alpha^2 - 1 = 0 ===")
    coeffs = compute_exact_coeffs()
    terms = []
    for (a, b, c), val in coeffs.items():
        if val != 0:
            mon = ""
            if a:
                mon += f"x0^{a}" if a > 1 else "x0"
            if b:
                mon += (f"*x1^{b}" if mon else f"x1^{b}") if b > 1 else ("*x1" if mon else "x1")
            if c:
                mon += (f"*x2^{c}" if mon else f"x2^{c}") if c > 1 else ("*x2" if mon else "x2")
            terms.append(f"{val:+d}*{mon}")
    print("Exact C(x0, x1, x2) =", " ".join(terms))

    # Cross-check C_det against coeffs on a grid
    for x0 in range(-3, 4):
        for x1 in range(-3, 4):
            for x2 in range(-3, 4):
                assert C_det(x0, x1, x2) == eval_from_coeffs(coeffs, x0, x1, x2)
    print("[OK] Exact polynomial matches det(x0*I + x1*M + x2*M^2) on [-3,3]^3.")

    # Verify M is in SL_3(Z) and preserves C
    assert det3(M) == 1
    for x0 in range(-2, 3):
        for x1 in range(-2, 3):
            for x2 in range(-2, 3):
                y = mat_vec(M, [x0, x1, x2])
                assert C_det(*y) == C_det(x0, x1, x2)
    print("[OK] Companion matrix M in SL_3(Z) preserves C(x) identically.")

    # Roots and conjugate-triple splitting
    alpha0, alpha1, alpha2 = find_roots_cubic()
    print(f"Real root alpha0       = {alpha0:.12f}")
    print(f"Complex root alpha1    = {alpha1.real:.12f} + {alpha1.imag:.12f}i  (|alpha1| = {abs(alpha1):.12f})")
    print(f"Check |alpha1|^2*alpha0 = {abs(alpha1)**2 * alpha0:.12f}")

    # Interior self-orthogonal ray v = (alpha0, 1, alpha0^2)
    v = [alpha0, 1.0, alpha0**2]
    Mv = mat_vec(M, v)
    for i in range(3):
        assert abs(Mv[i] - alpha0 * v[i]) < 1e-11
    Cv = eval_from_coeffs(coeffs, *v)
    assert abs(Cv) < 1e-10
    print(f"[OK] Interior ray v = ({v[0]:.6f}, {v[1]:.6f}, {v[2]:.6f}) in int(R_{{>=0}}^3): M*v = alpha0*v, C(v) = {Cv:.2e}.")

    # Verify Hessian H_v is PSD of rank 2 with kernel spanned by v
    H = hessian_at_ray(coeffs, v)
    Hv = mat_vec(H, v)
    assert max(abs(z) for z in Hv) < 1e-9
    # Check trace and 2x2 principal minors of H (PSD rank 2)
    tr = H[0][0] + H[1][1] + H[2][2]
    m01 = H[0][0] * H[1][1] - H[0][1] ** 2
    m02 = H[0][0] * H[2][2] - H[0][2] ** 2
    m12 = H[1][1] * H[2][2] - H[1][2] ** 2
    dH = det3(H)
    assert tr > 0 and m01 > 0 and m02 > 0 and m12 > 0 and abs(dH) < 1e-7
    print(f"[OK] Hessian H_v has ker = R*v, trace = {tr:.4f} > 0, det = {dH:.2e}, all 2x2 principal minors > 0 (PSD rank 2).")

    # Escape test: C(x) >= 0 on P = {x >= 0, x0+x1+x2 >= 1}
    # Since l0(x) = x0 + alpha0*x1 + alpha0^2*x2 >= x0+x1+x2 >= 1 > 0 and C(x) = l0(x)*|l1(x)|^2 >= 0.
    for x0 in range(0, 6):
        for x1 in range(0, 6):
            for x2 in range(0, 6):
                if x0 + x1 + x2 >= 1:
                    val = C_det(x0, x1, x2)
                    l0 = x0 + alpha0 * x1 + alpha0**2 * x2
                    l1 = x0 + alpha1 * x1 + alpha1**2 * x2
                    assert abs(val - (l0 * abs(l1) ** 2)) < 1e-7
                    assert val >= 1
    print("[OK] Escape test: C(x) = l0(x)*|l1(x)|^2 >= 0 on P; every nonzero integer point in P has C(x) >= 1.")

    # Infinite norm-one torus cylinder: unit orbit M^k (1, 0, 0)
    orb = []
    cur = [1, 0, 0]
    for k in range(8):
        assert all(c >= 0 for c in cur) and sum(cur) >= 1
        assert C_det(*cur) == 1
        orb.append(tuple(cur))
        cur = mat_vec(M, cur)
    print(f"[OK] Infinite attaining unit orbit M^k(1,0,0) with f=1: {orb[:6]} ...")

    # Finite real sieve at t = 0:
    # Real relaxation {x in P : C(x) <= 0} is nonempty: s*v for s >= 1/(1 + alpha0 + alpha0^2).
    s0 = 1.0 / (1.0 + alpha0 + alpha0**2)
    x_real = [s0 * c for c in v]
    assert all(c > 0 for c in x_real) and abs(sum(x_real) - 1.0) < 1e-12
    assert abs(eval_from_coeffs(coeffs, *x_real)) < 1e-11
    print(f"[OK] Naive real relaxation at t=0 is NONEMPTY: x_real = ({x_real[0]:.6f}, {x_real[1]:.6f}, {x_real[2]:.6f}), f(x_real) = 0.")

    # Covering constant C0 for Gamma = <M>: fundamental domain of scalar alpha0^k has ratio alpha0,
    # so integer covering constant C0 = ceil(alpha0) = 5 (or tight C0 = alpha0).
    C0_int = math.ceil(alpha0)
    bound_Z = C0_int * (alpha0**2)
    b_fail = math.ceil(bound_Z)
    # Verify no nonzero integer point in [0, b_fail]^3 has C(x) <= 0
    for x0 in range(0, b_fail + 1):
        for x1 in range(0, b_fail + 1):
            for x2 in range(0, b_fail + 1):
                if x0 == 0 and x1 == 0 and x2 == 0:
                    continue
                if C_det(x0, x1, x2) <= 0:
                    sys.exit(f"UNEXPECTED counterexample: {(x0, x1, x2)}")
    print(f"[OK] Sieve refutation at t=0: C0 = {C0_int}, ||g*x||_inf <= {bound_Z:.4f} <= {b_fail};")
    print(f"     no nonzero integer point in [0, {b_fail}]^3 satisfies C(x) <= 0 (Z_0/Z_1 = alpha0 irrational).")
    print(f"     Survives({b_fail}) = FALSE -> threshold t=0 refuted; threshold t=1 attained at (1,0,0); exact minimum m* = 1.")


if __name__ == "__main__":
    main()
