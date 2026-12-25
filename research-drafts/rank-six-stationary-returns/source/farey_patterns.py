"""Expanded fixtures for anonymous Farey grammar replay. No numeric run lengths in rules."""
from exact import check as require


def pattern_bracket(N,M,a,rules):
    def check(ok):
        if not ok:
            raise ValueError("invalid anonymous navigation template")
    cap=2*N+1
    ident=(1,0,0,1)
    P=(1,2,1,1)
    labels={}
    cached={}
    def mult(m,n):
        w,x,y,z=m; a,b,c,d=n
        return tuple(min(cap,v) for v in (w*a+x*c,w*b+x*d,y*a+z*c,y*b+z*d))
    def power(base,k):
        prod=ident
        while k:
            if k%2: prod=mult(prod,base)
            k//=2
            if k: base=mult(base,base)
        return prod
    def append(v):
        nonlocal P
        P=mult(P,v)
        p,s,q,t=P
        check(P[0]<cap and P[1]<cap and 0<q<=N and 0<t<=N and M*p<a*q and a*t<M*s)
    def visit(i):
        nonlocal P
        if i in cached:
            v=cached[i];append(v);return v
        rule=rules[i]
        op=rule[0]
        if op in ('L','U'):
            label=rule[1];p,s,q,t=P
            d,e=a*q-M*p,M*s-a*t
            if label not in labels:
                labels[label]=min((d-1)//e,(N-q)//t) if op=='L' else min((e-1)//d,(N-t)//q)
            k=labels[label];check(k>=1)
            v=(1,0,k,1) if op=='L' else (1,k,0,1)
            append(v)
        elif op=='cat':
            _,j,k=rule;check(0<=j<i and 0<=k<i)
            l=visit(j);r=visit(k);v=mult(l,r)
        elif op=='pow':
            _,j,k=rule;check(0<=j<i and 1<=k<=2*N.bit_length()+4)
            x=visit(j);r=power(x,k-1);append(r);v=mult(x,r)
        else:
            raise ValueError("invalid grammar opcode")
        cached[i]=v
        return v
    visit(len(rules)-1)
    p,s,q,t=P
    check(q+t>N and s*q-p*t==1)
    return [[p,q],[s,t]],labels

def check_pattern_fixture():
    # N=100 and nearest odd dyadic; the first lower run binds b.
    N=100
    M=1<<(3*N.bit_length()+8)
    lo,hi=M,2*M
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**3<2*M**3: lo=mid
        else: hi=mid
    a=lo if lo%2 else hi
    # U:a L:b U:c (L:b U:b) L:b ; implement suffix as (L:b U:b)^1 L:b.
    rules=[('U','a'),('L','b'),('U','c'),('U','b'),('cat',0,1),('cat',4,2),
           ('cat',1,3),('cat',5,6),('cat',7,1)]
    pair,labels=pattern_bracket(N,M,a,rules)
    require(labels=={'a':2,'b':1,'c':5}, 'inferred run labels')
    p,q=pair[0];s,t=pair[1]
    require(s*q-p*t==1 and q+t>N and p**3<2*q**3 and s**3>2*t**3, "bracket at 100")
    for bad in ((('pow',6,2),('cat',5,7)), (('pow',6,1000),('cat',5,7))):
        try: pattern_bracket(N,M,a,rules[:7]+list(bad))
        except ValueError: pass
        else: raise AssertionError("accepted bad template")
    n=42813
    modulus=1<<(3*n.bit_length()+8)
    left,right=modulus,2*modulus
    while right-left>1:
        mid=(left+right)//2
        if mid**3<2*modulus**3: left=mid
        else: right=mid
    numerator=left if left%2 else right
    extra=[('U','a'),('L','b'),('U','c'),('U','b'),('L','d'),('U','e')]
    # U:a L:b U:c L:b U:b L:d U:b (L:b U:e)^2 .
    prefix=0
    for j in (1,2,1,3,4,3):
        extra.append(('cat',prefix,j));prefix=len(extra)-1
    extra.append(('cat',1,5));extra.append(('pow',len(extra)-1,2))
    extra.append(('cat',prefix,len(extra)-1))
    p2,counts=pattern_bracket(n,modulus,numerator,extra)
    require(counts=={'a':2,'b':1,'c':5,'d':4,'e':8}, 'repeated pattern labels')
    (i,j),(k,l)=p2
    require(k*j-i*l==1 and j+l>n and i**3<2*j**3 and k**3>2*l**3, "bracket at 42813")
    return {"order100": pair, "order42813": p2, "inferred": counts, "rejected": 2}
if __name__=='__main__':
    print(check_pattern_fixture())
