"""Exact arithmetic certificate for big-visit.md. Standard Python only."""
from itertools import combinations, permutations
from math import gcd, isqrt, prod

M = 2114842146729267139
CERT = {
    M: (2, {2:1, 3:1, 352473691121544523:1}),
    352473691121544523: (2, {2:1, 3:1, 2194457:1, 26770000591:1}),
    2194457: (3, {2:3, 11:2, 2267:1}),
    26770000591: (3, {2:1, 3:2, 5:1, 271:1, 683:1, 1607:1}),
}
POINT = (
    144795175452703042922520973184058928827377921727819972727022065180281155603498690423525412213555865859,
    182430489476081984624818549121090470003654400427661828921780333898945152086935934389631449731810868372,
    229848013833540823945996052364922366555212549255591603844447207197511571148218815569807298576059196469,
    208830779579246769646590652483696241064517123712987834793371618791514652086290386519757188393704225095,
    301186102115129766576107289929177815545461594025211632117363783217720820766657750320125960461233483169,
    263110295057849429265878188860656524534256575707208458212833695569340892325332443158553986058551895533,

)
ROWS = (
    (2410677609286374060259, 695910621992115623785, -2514565550607460418493, 50507362364798433256, 438667960617311723029, -154726330134986583593),
    (-2905216050868272456539, -515287651282621036404, 1821612001423078228955, 646510719158647577367, 1400622383846300524243, -1751690438252367944170),
    (-3658937600463068187381, 2668562401156425822383, 1338926956467663095543, -822027544032065118767, -416376707524779821770, 122728742242778832748),
    (2111433041178319807751, -1239441579271149222280, -887207508368902794345, -816628963674608698540, 1137442780028615577339, -181426554167969191889),
    (2265227742987639240734, 357036879871468135586, -23466165571531319461, -4024115720477654357092, 1734236509777338908840, -264921299180226731301),
    (12625294482360637644337, 373599579629482928418, -1255701587767365227980, 666805265737382112752, -3712013722423796422103, -2390099130320562338185),
)


def prove_prime(m):
    if m not in CERT:
        assert 2 <= m < 3000 and all(m%j for j in range(2,isqrt(m)+1))
        return
    b,factors = CERT[m]
    assert m-1 == prod(p**e for p,e in factors.items())
    assert pow(b,m-1,m) == 1
    for p in factors:
        prove_prime(p)
        assert gcd(m,pow(b,(m-1)//p,m)-1) == 1


def value(m,h,x,z,y,v,w):
    return (36*((h-m)**3+h**3)+18*(x**3+z**3)+12*y**3+8*v**3+6*w**3
            -54*(h-m)*x*z-36*h*y*v-18*z*v*w-27*h*m*m)


def edge(h,y,z,A,c,d):
    L,e = h+2*c-d,3*(d-c)
    G = A*(L+e)
    U,V,W = y*y-L*z,z*z-G*y,y*z-L*G
    D = W*W-U*V
    C = A*A*U**3+V**3+A*(3*U*V*W-W**3)
    F = C+A*A*U**3-V**3
    assert C*D != 0
    b,r = divmod(2*C*L+e*F,D)
    assert r == 0 and b*b == 4*C+A*A*e*e*(W*W-4*U*V)
    assert b*D-e*F == 2*C*L
    assert D*y == L*W*V+G*U*U and D*z == G*W*U+L*V*V
    return C


def cube_floor(t):
    lo,hi = 0,1 << ((t.bit_length()+2)//3)
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**3 <= t:
            lo = mid
        else:
            hi = mid
    assert lo**3 <= t < (lo+1)**3
    return lo


def rows():
    S = 2**429
    approx = [cube_floor(A*S**3) for A in (2,4,3,9,6)]
    for r in ROWS:
        size = sum(map(abs,r[1:]))
        assert size + abs(S*r[0]+sum(a*b for a,b in zip(approx,r[1:]))) < 2**73
    det = 0
    for p in permutations(range(6)):
        sign = (-1)**sum(a>b for a,b in combinations(p,2))
        det += sign*prod(ROWS[i][j] for i,j in enumerate(p))
    assert abs(det) == 1


def check():
    prove_prime(M)
    assert 2**60 < M < 2**61
    assert all(gcd(a,b)==1 for a,b in combinations((M,)+POINT,2))
    assert min(POINT)>0 and M*2**275 < POINT[0] < M*2**276
    cost = value(M,*POINT)
    assert -36*M**3 < 60*cost and 64*cost < -36*M**3
    h,x,z,y,v,w = [6*t for t in POINT]
    c1 = edge(h,x,z,2,-5*M,-4*M)
    c2 = edge(h,y,v,3,-M,-2*M)
    J = x*y-(h-3*M)*w
    assert 0 < J*J < 10**6*M**3*h
    rows()
    print('prime, pairwise gcds, height, cost and determinant passed')
    print('residual reconstruction moduli',2*abs(c1),2*abs(c2))
    print('mixed residual',J)


if __name__ == '__main__':
    check()
