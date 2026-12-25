"""Expanded reference for the modular extremum theorem. All comparisons are exact."""
from algebra import add
from exact import check


def icbrt(n):
    lo,hi=0,1<<((n.bit_length()+2)//3)
    while hi-lo>1:
        m=(hi+lo)//2
        if m**3<=n:
            lo=m
        else:
            hi=m
    return hi if hi**3<=n else lo


def strict_limit(K,b):
    check(K.sign(b)>0 and K.sign(add([1],[-4*v for v in b]))>=0,"beta range")
    def enough(q):
        return K.sign(add([q*c for c in b],[-1]))>=0
    lo,hi=0,4
    while not enough(hi):
        hi*=2
    while hi-lo>1:
        m=(hi+lo)//2
        if enough(m):
            hi=m
        else:
            lo=m
    return lo


def setup(K,b):
    N=strict_limit(K,b)
    M=1<<(3*N.bit_length()+8)
    a=icbrt(2*M**3)
    a+=1-a%2
    check((a-1)**3<2*M**3<(a+1)**3,"dyadic approximation")
    return N,M,a


def score(K,alpha,b,p,q):
    e=add([p],[-q*x for x in alpha])
    b2=K.times(b,b)
    return K.sign(add(add(K.times(e,e),[q*q*x for x in K.times(b2,b2)]),[-x for x in b2]))


def verify_pair(K,alpha,b,record):
    N,M,a=setup(K,b)
    check(not add(K.times(K.times(alpha,alpha),alpha),[-2]),"slope field")
    check([N,M,a]==record["scale"],"scale")
    (p,q),(s,t)=record["pair"]
    check(all(type(x) is int for x in (p,q,s,t)) and 1<=q<=N and 1<=t<=N
          and q+t>N and s*q-p*t==1,"unimodular bracket")
    check(p*M<a*q and a*t<s*M,"order bracket")
    residues=[a*q-M*p,a*t-M*(s-1)]
    check(residues==record["residues"] and
          [r*pow(a,-1,M)%M for r in residues]==[q,t],"modular address")
    signs=[score(K,alpha,b,p,q),score(K,alpha,b,s,t)]
    check(signs==record["signs"] and record["strict"]==(min(signs)<0),"strict decision")
    return record["strict"]


def generate(K,alpha,b):
    N,M,a=setup(K,b)
    rs=[a*q%M for q in range(1,N+1)]
    left,right=min(rs),max(rs)
    j=pow(a,-1,M)
    q,t=j*left%M,j*right%M
    p,s=a*q//M,1+a*t//M
    signs=[score(K,alpha,b,p,q),score(K,alpha,b,s,t)]
    r=dict(scale=[N,M,a],pair=[[p,q],[s,t]],residues=[left,right],signs=signs,strict=min(signs)<0)
    verify_pair(K,alpha,b,r)
    # Independent expanded exhaustive search, including every denominator.
    actual=any(score(K,alpha,b,x,y)<0 for y in range(1,N+1)
               for x in (a*y//M,a*y//M+1))
    check(actual==r["strict"],"exhaustive residual")
    return r
