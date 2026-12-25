"""Univariate positivity certificates for ordinary sparse cube-root sums."""
from fractions import Fraction as Q
from math import factorial, gcd, lcm, prod


def trim(a):
    p=list(map(Q,a))
    while p and not p[-1]:
        p.pop()
    return p


def plus(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b)))])


def times(a,b):
    c=[Q(0)]*(len(a)+len(b))
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            c[i+j]+=v*w
    return trim(c)


def at(p,x):
    z=Q(0)
    for a in reversed(p):
        z=z*x+a
    return z


def divide(a,b):
    p=trim(a);b=trim(b)
    if not b:
        raise ValueError("zero divisor")
    quot=[Q(0)]*max(0,len(p)-len(b)+1)
    while len(p)>=len(b):
        d=len(p)-len(b)
        u=p[-1]/b[-1]
        quot[d]=u
        p=plus(p,[Q(0)]*d+[-u*c for c in b])
    return trim(quot),p


def exactdiv(a,b):
    q,r=divide(a,b)
    if r:
        raise ValueError("nonexact polynomial division")
    return q


def monic(a):
    return [v/a[-1] for v in a] if a else []


def pgcd(a,b):
    while b:
        a,b=b,divide(a,b)[1]
    return monic(a)


def derivative(p):
    return [i*c for i,c in enumerate(p)][1:]


def one_sign(p):
    """Return +/-1 for a nonzero polynomial of one sign on [0,infinity), else 0."""
    p=trim(p)
    if not p:
        return 0
    s=1 if p[-1]>0 else -1
    # Yun decomposition, retaining only factors of odd multiplicity.
    f=monic(p)
    repeated=pgcd(f,derivative(f))
    w=exactdiv(f,repeated);odd=[Q(1)];i=1
    while len(w)>1:
        common=pgcd(w,repeated)
        if i%2:
            odd=times(odd,exactdiv(w,common))
        w=common;repeated=exactdiv(repeated,common);i+=1
    while odd and odd[0]==0:
        odd=odd[1:]
    if len(odd)<=1:
        return s
    seq=[odd,derivative(odd)]
    while True:
        r=divide(seq[-2],seq[-1])[1]
        if not r:
            break
        seq.append([-c for c in r])
    def variations(vals):
        signs=[v>0 for v in vals if v]
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    roots=variations([u[0] for u in seq])-variations([u[-1] for u in seq])
    return s if roots==0 else 0


def certificate(terms,k=0):
    if not isinstance(k,int) or k<0:
        raise ValueError("primitive order")
    c={}
    for a,coef in terms:
        if type(a) is not int or a<=0:
            raise ValueError("radicand")
        c[a]=c.get(a,0)+Q(coef)
    c={a:q for a,q in c.items() if q}
    if not c:
        return None
    den=lcm(*(q.denominator for q in c.values()))
    P=[];B=[Q(1)]
    for a in c:
        B=times(B,[a,1])
    for a,q in c.items():
        P=plus(P,[den*q*a*v for v in exactdiv(B,[a,1])])
    # k-fold zero-based primitive divided by t^k.
    prim=[Q(factorial(i),factorial(i+k))*v for i,v in enumerate(P)]
    s=one_sign(prim)
    if s==0:
        return None
    m=len(c)
    J=lcm(*range(1,m+1)) if k==0 else factorial(m+k)
    gap=8*(3**k)*den*int(at(B,2))*J
    return dict(sign=s,order=k,denominator=den,numerator=list(map(int,P)),
                scaled_primitive=[str(v) for v in prim],inverse_gap_bound=gap)


def multiplier(T,a):
    lo,hi=0,T
    while hi-lo>1:
        m=(hi+lo)//2
        if m**3*a>=T**3:
            hi=m
        else:
            lo=m
    return hi


def rescale(terms,T):
    out=[]
    for a,c in terms:
        k=multiplier(T,a)
        out.append((a*k**3,Q(c)/k))
    return out


def stieltjes_tests():
    primes=[2,3,5,7,11,13,17,19]
    terms=[(a,Q(1,a*prod(b-a for b in primes if a!=b))) for a in primes]
    c=certificate(terms)
    if not c or c["sign"]!=1 or len(c["numerator"])!=1:
        raise ValueError("alternating independent field family")
    # Encode a desired numerator via its residues at -a.
    nodes=[1,2,3]
    # P changes sign, but its first primitive is t*((t-1)^2+1/5).
    p=[Q(6,5),-4,3]
    mix=[(a,Q(at(p,-a),a*prod(b-a for b in nodes if a!=b))) for a in nodes]
    if certificate(mix) is not None or certificate(mix,1)["sign"]!=1:
        raise ValueError("primitive order separation")
    comparison=[(2,1),(3,1),(1,-3)]
    if certificate(comparison) is not None:
        raise ValueError("one sign-change control")
    for T in [2**j for j in range(20)]:
        fixed=certificate(rescale(comparison,T))
        if fixed:
            break
    if not fixed or fixed["sign"]!=-1:
        raise ValueError("rescaled signed sum")
    for poly,expected in [([0],0),([-1,1],0),([1,-2,1],1),([0,-1,2,-1],-1)]:
        if one_sign(poly)!=expected:
            raise ValueError("multiplicity boundary")
    return dict(prime_rank=len(primes),alternating=c,primitive=certificate(mix,1),
                first_rescaling=T,rescaled=fixed)


if __name__=="__main__":
    print(stieltjes_tests())
