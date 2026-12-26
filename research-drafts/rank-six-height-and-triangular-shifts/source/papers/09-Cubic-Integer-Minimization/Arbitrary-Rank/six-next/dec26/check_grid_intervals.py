"""Integer checks for the two grid blocks in grid-intervals.md."""
from math import isqrt

ROW = (
    -1580664393169381830059591275993,
    -1678765002345132241347244376,
    13665162949067990650730032695,
    1023678129179356882761857208,
    -5848407898150921080467060864,
    -5748099523445782898652989918,
    -25620349110197566544164132689,
    886114218721199030323208688240,
)


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    p, q = 1, 0
    for _ in range(24):
        p, q = 10*p + 101*q, p + 10*q
    assert p*p - 101*q*q == 1 and ROW[-1] == q
    m = (p + 1)//2
    assert m == 4452668842127381259040196654401
    scale = 1 << 1024
    roots = []
    for i in range(8):
        target = (1 << i) * scale**8
        r = isqrt(isqrt(isqrt(target)))
        assert r**8 <= target < (r + 1)**8
        roots.append(r)
    w = sum(map(abs, ROW[1:]))
    slope = abs(sum(u*v for u, v in zip(ROW, roots))) + w
    assert 1000*w < 212*m
    assert 1000*m**5*(isqrt(m) + 1)*slope < scale
    root = isqrt(101*scale**2)
    assert root**2 <= 101*scale**2 < (root + 1)**2
    assert 249*scale < 1000*m*(p*scale - q*(root + 1))
    assert 1000*m*(p*scale - q*root) < 251*scale
    print("one row works on the block starting at", m)

    n = 2*q
    assert n == 1772228437442398060646417376480
    assert n > 10**6 and n**2 > 2*10**7 and n**5 > 2*41**7
    assert (10 + 5)*1000 + 19 < 19*1000
    print("norm and determinant thresholds passed on the block starting at", n)


if __name__ == "__main__":
    check()
