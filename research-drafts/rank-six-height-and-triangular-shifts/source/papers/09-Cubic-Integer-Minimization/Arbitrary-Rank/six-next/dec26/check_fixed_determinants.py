"""Symbolic edge identities and inverse tests in fixed-determinants.md."""
from math import gcd

from sympy import expand, symbols


def identities():
    A, u, v, P, Q, h, c, d = symbols("A u v P Q h c d")
    L, G = u*Q, v*P
    y, z = u*P, v*Q
    B = P*v - A*Q*u
    C, D, T = u*P**2-v*Q**2, v**3-A**2*u**3, Q*v**2-A*u**2*P
    assert expand(y*z-L*G) == 0
    assert expand(y**2-L*z-u*C) == 0
    assert expand(z**2-G*y+v*C) == 0
    assert expand(B**2*u*v-T**2-C*D) == 0
    assert expand(v*T+A*B*u**2-D*Q) == 0
    assert expand(A*u*T+B*v**2-D*P) == 0
    assert expand((h+c)*(h+d)-(h+2*c-d)*(h+2*d-c)-2*(d-c)**2) == 0


def small_edges():
    cases, shared = 0, 0
    for A, c, d in ((2, -5, -4), (3, -1, -2)):
        B = 3*A*(d-c)
        for h in range(12, 500, 6):
            L, G = h+2*c-d, A*(h+2*d-c)
            assert -A*(h+c)*(h+d) % (6 if A == 2 else 18) != 0
            for u in range(1, L+1):
                Q, rem = divmod(L, u)
                if rem:
                    continue
                for P in range(1, G+1):
                    v, rem = divmod(G, P)
                    if rem or gcd(P, Q) != 1:
                        continue
                    D, T = v**3-A**2*u**3, Q*v**2-A*u**2*P
                    assert D != 0 and B == P*v-A*Q*u
                    assert divmod(v*T+A*B*u*u, D) == (Q, 0)
                    assert divmod(A*u*T+B*v*v, D) == (P, 0)
                    cases += 1
                    shared += gcd(u, v) > 1
    assert shared
    print("Rank-one reconstructions:", cases, "with shared u,v factors:", shared)


if __name__ == "__main__":
    identities()
    small_edges()
