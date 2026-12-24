"""Exact identities for How Infinity Makes the Rank-Three Cubic Search Finite.
Run python3 check.py with SymPy. No floating sign tests.
"""
from itertools import combinations_with_replacement as comb, product
from math import prod
import sympy as s

X = s.Matrix(s.symbols('x y z'))
p = s.Matrix([s.Rational(1, 2), 0, 0])
M = s.Matrix([[1,2,2],[1,1,2],[1,1,1]])
B = M**-4
def N(v):
    x,y,z = v
    return x**3 + 2*y**3 + 4*z**3 - 6*x*y*z
def orbit(i):
    return M**(4*i)*p-p
assert [w for w in product(range(2),repeat=3) if N(w)==1] == [(1,0,0),(1,1,1)]
assert B.det() == 1 and B*p-p == s.Matrix([-4,-1,3])
assert all(any(not u.is_integer for u in M**j*p-p) for j in range(1,4))
assert not any(v%2 for v in M**4-s.eye(3))
x,y,z = X
assert s.expand(8*N(X+p)-8*N(X)) == 12*x*x-24*y*z+6*x+1
assert s.expand(N(B*(X+p))-N(X+p)) == 0
assert [sum(orbit(i)) for i in range(3)] == [0,88,19390]
for i in range(1,9):
    assert B*(orbit(i)+p)-p == orbit(i-1)
    assert 8*N(orbit(i)+p) == 1
print('Ternary translate, least power, polynomial identity and eight steps OK')

# Source data from the signed septic benchmark, E3 septic-curve-and-sym2-syzygies/
# verify.py, C and Q. Its polynomial uses the NEGATIVE of the listed Q.
C = [0, 16, 0, -4, 2, 16, 0, -4, -4, -24, 6, 0, -8, -6, -4, 0, 4, -22, 6, 0, 6, 8, 2, 8, -6, 4,
 8, 6, -4, -2, -4, -6, -8, 8, -10, 0, 0, 4, -6, 8, 14, -16, -2, 4, -1, -4, 8, 2, 1, 0, 0,
 -3, 4, 3, 0, 4]
Q = [-66770813945073170903361116535607908, -2416120935717085646524594376234717,
 11029066881052718689250472008971239, -11718522648485116907446304319508227,
 1387805392827747701852261268541692]

n = 6
v = s.symbols('x:6')
r = s.Symbol('r')
d = [r**i for i in range(n)]
def red(f):
    return s.rem(s.expand(f), r**7-2, r)
def ray(f):
    return red(f.subs(dict(zip(v,d))))
def positive(f):
    # Outward evaluation on a rational isolating interval
    lo = s.Rational(1104089,10**6)
    hi = lo + s.Rational(1,10**6)
    assert lo**7 < 2 < hi**7
    return sum(min(f.coeff(r,i)*lo**i, f.coeff(r,i)*hi**i)
               for i in range(7)) > 0

assert len(C)==56
G = sum(c*prod(v[i] for i in ix) for c,ix in zip(C,comb(range(n),3)))
assert all(ray(G.diff(y)) == 0 for y in v)
H = s.hessian(G,v).subs(dict(zip(v,d)))[1:,1:]
for j in range(1,n):
    assert positive(red(H[:j,:j].det(method='domain-ge')))
print('Septic gradient and five strict principal minors OK')

u = [(1,1,0,2),(1,2,0,3),(1,3,0,4),(1,4,0,5),
     (2,2,0,4),(2,3,0,5),(2,4,1,5)]
basis = [v[i]*v[j]-v[k]*v[l] for i,j,k,l in u]+[v[2]*v[5]-2*v[0]**2]
assert all(ray(q) == 0 for q in basis)
mon = [v[i]*v[j] for i,j in comb(range(n),2)]
forms = [G.diff(y) for y in v]+basis
assert s.Matrix([[s.Poly(f,v).coeff_monomial(q) for q in mon]
                 for f in forms]).rank()==14
A = s.Matrix([[ray(q.diff(y)) for q in basis] for y in v[1:]])
det = red(H.det(method='domain-ge'))
inv = red(s.invert(det,r**7-2,r))
J = (H.adjugate().applyfunc(red)*inv).applyfunc(red)
Z = (J*A).applyfunc(red)
assert (H*Z-A).applyfunc(red).is_zero_matrix
W = (A.T*Z).applyfunc(red)
S = W.applyfunc(lambda f:f.coeff(r,6))
assert S == S.T
assert [s.sign(S[:i,:i].det()) for i in range(1,9)] == [1,1,-1,1,-1,-1,1,-1]
q = s.Matrix(Q+[0]*3)
assert (q.T*S*q)[0] == 0
# A second isotropic ray, obtained by taking a secant through q.
e = s.eye(8)[:,7]
w = S[7,7]*q-2*(e.T*S*q)[0]*e
assert s.Matrix.hstack(q,w).rank()==2 and (w.T*S*w)[0]==0
for t in (q,w):
    cost = red((t.T*W*t)[0]/2)
    assert cost.coeff(r,6)==0
    assert red((t.T*A.T*(-Z*t))[0]+cost*2)==0
print('Translation quotient basis, slope signature (3,5), two isotropic classes OK')

# Scalar cubics bounded on the open tube, modulo constants.
# Linear equations: gradient of the cubic part at d is zero, then the
# t*error and t terms vanish. A good prime supplies a lower rank.
# The stationary polynomial supplies the matching upper bound over Q.
def coords(t):
    return [t.coeff(r,i) for i in range(7)]
cubics = [prod(v[i] for i in ix) for ix in comb(range(n),3)]
def grad_col(f):
    return [c for x in v for c in coords(ray(f.diff(x)))]
kernel = s.Matrix([grad_col(f) for f in cubics]).T.nullspace()
assert len(kernel)==14
gens = [s.Matrix(cubics).dot(k) for k in kernel]
def bounded_dim(t):
    a = s.Matrix([0]+list((-Z*t).applyfunc(red)))
    def column(f):
        h = s.hessian(f,v).applyfunc(ray)
        g = s.Matrix([ray(f.diff(y)) for y in v])
        # ray(f') = 0 for cubics. Include separately the linear term below.
        if f in gens:
            u = (h*a).applyfunc(red)
            b = red((a.T*u)[0]/2)
        elif f in mon:
            u = g
            b = red(g.dot(a))
        else:
            u = s.zeros(n,1)
            b = ray(f)
        return [c for z in u for c in coords(z)]+coords(b)
    cols = [column(f) for f in gens+mon+list(v)]
    prime = 1000003
    assert s.isprime(prime)
    def mod(m):
        return int(m.p)*pow(int(m.q),-1,prime) % prime
    matrix = s.Matrix(cols).applyfunc(mod).to_DM().convert_to(s.GF(prime))
    assert len(cols)==41 and matrix.rank()==40

for t in (q,w):
    bounded_dim(t)
print('Two bounded-cubic matrices of rank 40 mod 1000003 OK')

# Sections 12-13. No interpolation matrices of size H(181) are built.
# Directly count monomials after the two weights are imposed, subtract
# multiples of UVL, and compare with independent residue-class sums.
from functools import lru_cache
from math import comb as choose
from fractions import Fraction as Fr

def level_dim(n):
    return choose(n+6, 6) - choose(n+3, 6)

def jets(l):
    # Reduce the initial equation in s^3.
    return sum(choose((l-2*j)//3 + 5, 5) for j in range(3) if 2*j <= l)

@lru_cache(None)
def joint(n, l, common):
    k = 3*n-l
    assert k >= n >= 1
    result = 0
    for a in range(n+1):
        for b in ([a] if common else range(n-a+1)):
            u = max(0, (k-a+2)//3)
            v = max(0, (k-b+2)//3)
            left = n - a - (0 if common else b) - u - v
            if left < 0:
                continue
            # Free variables include the increments to u and v.
            dim = 5 if common else 4
            result += choose(left+dim, dim)
            left -= 1 + (u == 0) + (v == 0)
            if left >= 0:
                result -= choose(left+dim, dim)
    def coef(d):
        return sum((i+1)*choose(d-2*i+3,3) for i in range(d//2+1))
    if common:
        other = sum(choose(d+5,5) for e in range(3)
                    if (d := n-e-2*((k-e+2)//3)) >= 0)
    else:
        other = sum(coef(n-(k+2*e+2)//3-(k+2*j+2)//3)
                    for e,j in product(range(3),repeat=2))
    assert other == result
    return result

def remaining(n, m, w):
    loss = jets(2*n)-jets(2*n-w)
    val = level_dim(n)-level_dim(n-m)-7*loss
    if w >= 2*m:
        savings = min(joint(n,2*n,c)-joint(n-m,2*n-w,c) for c in [0,1])
        val += 11*savings-5
    return val

assert Fr(3)-Fr(112,81)*Fr(9,4)+Fr(11,36)*Fr(1,2)==Fr(1,24)
assert [joint(34,68,c) for c in [0,1]] == [7651,10374]
first = level_dim(34)-7*jets(68)+11*7651-5
assert first == 7072
# For w<2m the separate bound is smallest at w=2m-1.
cases = [(remaining(181,m,w), m, w)
         for m in range(1,35) for w in range(2*m-1,9*m//4+1)]
assert len(cases)==204 and min(cases)==(57138,4,9)
print("Degrees 34 and 181, two counts agree. First margin", first,
      "worst (margin,M,w)", min(cases), "over",len(cases),"tests")


# Section 14. Normalize a seven-cycle as addition by one, fixing label
# zero as the physical site. Check all possible complex conjugations.
from itertools import combinations
def pairings(labels):
    if not labels:
        yield {}
        return
    i = min(labels)
    for j in sorted(labels-{i}):
        for rest in pairings(labels-{i,j}):
            yield {i:j,j:i,**rest}

triples = set(combinations(range(7),3))
def orbit(seed, inv):
    todo, seen = list(seed), set()
    while todo:
        triple = todo.pop()
        if triple not in seen:
            seen.add(triple)
            todo.extend([tuple(sorted((i+1)%7 for i in triple)),
                         tuple(sorted(inv[i] for i in triple))])
    return seen

sizes = []
for inv in pairings(set(range(1,7))):
    inv[0]=0
    forced = orbit([tuple(sorted((0,i,inv[i]))) for i in range(1,7)],inv)
    sizes.append(len(forced))
    if forced != triples:
        assert all(inv[i]==(-i)%7 for i in range(7))
        assert orbit([min(triples-forced)], inv) == triples-forced
        incidence = s.Matrix([[int(set(pair)<=set(t)) for t in sorted(forced)]
                              for pair in combinations(range(7),2)])
        assert abs(incidence.det()) == 576
assert sorted(sizes)==[21]+[35]*14
assert Fr(7,5)+Fr(1,6)*(2-Fr(7,5))==Fr(3,2)
print("15 conjugations, orbit sizes 35 (14 times) and 21+14; determinant 576 OK")


# Section 15. Enumerate the possible invariant edge sets and check that
# reflection and translation carry each incident edge to both endpoints.
def edge(i,j):
    return tuple(sorted((i%7,j%7)))
graphs = 0
for size in (1,2):
    for steps in combinations((1,2,3),size):
        graph = {edge(i,i+d) for i in range(7) for d in steps}
        assert len(graph)==7*size
        graphs += 1
        for d in steps:
            cycle = [d*i%7 for i in range(7)]
            assert len(set(cycle))==7
            for i in range(7):
                assert {edge(cycle[i],cycle[(i+j)%7]) for j in (-1,1)} == {
                    edge(cycle[i],cycle[i]+j*d) for j in (-1,1)}
                assert edge(cycle[i],cycle[i-1]) in graph
assert graphs==6
print("Six reduced cyclic edge sets and both endpoint transports OK")

# Sections 16-19. Surface extremes and cyclic edge incidence bounds.
for m in (2,4,6):
    for mu in range(2,m+1):
        for mult in range(1,mu//2+1):
            cost = Fr(4*mult*mu,mu+4*mult)
            if cost >= Fr(m,2) and (m,mu)!=(6,5):
                assert mu==m and (mult==m//2 or (m,mult) in [(6,2),(4,1)])
            assert cost<=Fr(2*m,3)
for size,limit in [(1,4),(2,7),(3,10)]:
    for steps in combinations((1,2,3),size):
        graph = {edge(i,i+d) for i in range(7) for d in steps}
        assert max(sum(set(pair)<=set(J) for pair in graph)
                   for J in combinations(range(7),5))>=limit
print("Surface multiplicity cases and five-set incidence bounds OK")

# Trace proof: sample interpolation and regular-part calculation.
for sites in (list(range(7)),[-9,-4,2,3,7,11,20]):
    mat=s.Matrix([[b**j for j in range(13)] for b in sites]+
                 [[0]+[j*b**(j-1) for j in range(1,13)] for b in sites])
    assert mat.rank()==13
    z=s.Symbol('z')
    g=prod(z-b for b in sites)
    P=z**4-3*z+2
    val=lambda F,i:F.subs(z,sites[i])
    y=[val(P,i)/val(g.diff(z),i) for i in range(7)]
    assert sum(y)==sum(b*v for b,v in zip(sites,y))==0
    for i,b in enumerate(sites):
        reg=sum(y[j]/(b-c) for j,c in enumerate(sites) if i!=j)
        assert reg==(val(P.diff(z),i)-y[i]*val(g.diff(z,2),i)/2)/val(g.diff(z),i)
print("Two Hermite rank and partial fraction examples OK")

# Sections 20-23. Exhaust every septic label set and physical label.
# These are arithmetic checks of exponents, not a proof of (V).
exponents = []
for j in range(1,7):
    for I in combinations(range(7),j+1):
        axial = [int((i-k)%7 in I) for i in range(7) for k in range(7)]
        # Averaging translations for each individual physical label.
        for i in range(7):
            f = Fr(sum(axial[7*i:7*i+7]),7)
            assert f == Fr(j+1,7)
            loss = j-f
            gain = loss/2-f
            assert gain==Fr(4*j-3,14) and loss==Fr(6*j-1,7)
    exponents.append(((j+1)/gain,loss/gain))
assert exponents[0]==(28,10)
assert all(P>R and Q>S for (P,Q),(R,S) in zip(exponents,exponents[1:]))
assert exponents[1]==(Fr(42,5),Fr(22,5))
assert exponents[1][1]/2==Fr(11,5)
for degree in range(4,61):
    wall=Fr(3,2*degree-3)
    for j in range(2,degree):
        f=Fr(j+1,degree)
        assert f/(j-f)<=wall
        for beta in [wall+Fr(1,31),wall+1,wall+5]:
            slope=(j-f)*beta-f
            assert (j+1)/slope <= 3*degree/((2*degree-3)*beta-3)
            assert (j-f)/slope <= (2*degree-3)/((2*degree-3)*beta-3)
print('Septic exterior exponents and deficit-one bounds through degree 60 OK')

# Sections 24-28. Congruence price on the original translated norm.
A4 = s.Matrix([[1,2,2],[1,1,2],[1,1,1]])**4
assert A4.det()==1 and A4[:,0]==s.Matrix([73,58,46])
assert A4**2 % 8 == s.Matrix([[1,0,0],[4,1,0],[0,4,1]])
for a in range(1,14):
    q=2**a
    initial=(1,0,0)
    x=initial
    seen=set()
    for j in range(q):
        assert x not in seen
        seen.add(x)
        u,v,w=x
        x=((73*u+92*v+116*w)%(2*q),(58*u+73*v+92*w)%(2*q),
           (46*u+58*v+73*w)%(2*q))
    assert x==initial
print('Translated minimizer periods through modulus 8192 OK')

# Nested radical intervals, congruences, and points in a common box.
for mod in range(1,9):
    T=64*mod
    for i0,j0 in product(range(mod),repeat=2):
        for i,j in product(range(5),repeat=2):
            u=T//4+i0+i*mod
            v=T//4+j0+j*mod
            assert u%mod==i0 and v%mod==j0
            assert min(u,v,T-u-v)>=T//4 and max(u,v,T-u-v)<=T
print('Nested interval grids for all residue pairs modulo 1 through 8 OK')

# Sections 29-33. Sample the displayed units, without assuming they generate.
from bisect import bisect_left,bisect_right
def orbit_constants(d, unit, limit):
    u,v,w=unit
    x,y,z=1,0,0
    seq=[]
    for i in range(limit):
        assert x**3+d*y**3+d*d*z**3-3*d*x*y*z==1
        assert 0<=max(y,z)<=x
        seq.append(x)
        x,y,z=x*u+d*(y*w+z*v),x*v+y*u+d*z*w,x*w+y*v+z*u
    return seq
P2=orbit_constants(2,(1,1,1),2049)
P3=orbit_constants(3,(4,3,2),1200)
assert P3[-1]>2*P2[-1]
peaks=[]
for n,x in enumerate(P2[1:],1):
    for y in P3[bisect_left(P3,(x+1)//2):bisect_right(P3,2*x)]:
        k=bisect_right(P2,x)-bisect_left(P2,abs(x-y))
        if not peaks or k>peaks[-1][-1]:
            peaks.append((n,P3.index(y),k))
assert peaks==[(1,0,2),(2,1,3),(15,8,4),(193,103,5),(1529,816,8)]
assert all(b>=a for V in [P2,P3] for a,b in zip(V,V[1:]))
print('Rank-ten power samples, including eight third exponents at (1529,816), OK')

# Compare a compressed geometric count for interval lifts with explicit grids.
for H in range(1,101):
    for base in (2,3):
        a=0
        while base**(a+1)<=H:
            a+=1
        # j=0,...,base^t, residue t=1 mod 2
        length=(a+1)//2
        compressed=length+base*((base**2)**length-1)//(base**2-1)
        direct=sum(1 for t in range(1,a+1,2) for j in range(base**t+1))
        assert compressed==direct
print('Geometric interval sums with a residue test OK')

# For a prime p the order of multiplication by the displayed cubic unit
# divides the product-one count for the actual Frobenius permutation.
def mul_power(n,mod):
    a=s.eye(3)
    b=s.Matrix([[1,2,2],[1,1,2],[1,1,1]])
    while n:
        if n%2:
            a=(a*b)%mod
        b=(b*b)%mod
        n//=2
    return a
types=set()
for prime in s.primerange(5,200):
    roots=sum(i**3%prime==2 for i in range(prime))
    types.add(roots)
    bound={0:prime**2+prime+1,1:prime**2-1,3:(prime-1)**2}[roots]
    for level in range(1,4):
        assert mul_power(bound*prime**(level-1),prime**level)==s.eye(3)
assert types=={0,1,3}
print('All three Frobenius types and lifts through prime cubes below p=200 OK')
