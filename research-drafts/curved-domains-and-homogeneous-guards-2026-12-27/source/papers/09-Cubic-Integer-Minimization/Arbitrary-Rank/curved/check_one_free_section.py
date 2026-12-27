"""Integral polynomial sections and leading coefficients in one-free-section.md."""

from itertools import product

from check_one_free_hard import cubic, data, degree, dot, four, sq


def section(n, c, m):
    p = data(n)
    P = sq(p)
    K = P + (m+c)**2 - m
    h = [1] + p + [m+c, 0, 0, 0]
    j = len(h)
    h += [K, K-1, m+c-1] + four(P + 2*c - 3) + [0]*(len(p)+1)
    k = len(h)
    assert k == 2*len(p)+13 and sq(h) == 2*K*K
    x = [2*K*a for a in h]
    Y = [a*b for a in h for b in h]
    v = x + Y
    w = [2*K*K*a for a in v]
    H = sq(v+w)
    U = dot(v, w)
    W = w[k:]
    G = cubic(x, Y, w, [0]*4, H, U)
    G += (W[0]-sum(Y[::k+1]))**2
    G += (W[k+1]+W[2*k])**2 + (W[k+2]-W[3*k])**2
    G += (W[k]-n*W[0])**2
    M = 10**5*(k+3)
    y = Y[j*k]
    D = M*M*G + sq(Y[k:j*k:k]) - x[0] + y + (x[0]-2*y)**2
    J = M*M*G + (Y[0]-1)**2
    assert (D, J, y) == (m, 0, K)
    return x[0], sq(v), sq(w), U, H, D


def coefficient_test():
    # c=(0,1/2,1/2) has squared norm 1/2. 2*|x|^2-S^2
    # has degree at most three and coefficient 2*|d|^2 at degree two.
    count = 0
    for i, j, delta in product(range(-4, 5), repeat=3):
        def value(t):
            S = t*t+delta
            return 2*sq([2*t, S+2*i*t, S+2*j*t])-4*S*S
        assert value(1)+value(-1)-2*value(0) == 16*(1+i*i+j*j)
        count += 1
    return count


if __name__ == "__main__":
    count = 0
    for n, c in product((0, 1, 3, 7), (2, 4, 11)):
        paths = [section(n, c, m) for m in range(-25, 26)]
        ds = [degree(col) for col in zip(*paths)]
        assert ds == [2, 8, 16, 12, 16, 1]
        for m in (10**120+17, -10**120-11):
            section(n, c, m)
        count += len(paths)+2
    print(count, "section values with degrees", ds)
    print(coefficient_test(), "degree-two discrepancies")
