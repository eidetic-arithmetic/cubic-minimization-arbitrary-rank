"""Dense explicit real number fields. Coefficients in ascending powers."""
from fractions import Fraction as Q
from itertools import count, product
from math import isqrt,lcm
from exact import check,solve


def trim(a):
    a=list(map(Q,a))
    while a and not a[-1]:
        a.pop()
    return a


def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b)))])


def mul(a,b):
    c=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return trim(c)


def divrem(a,b):
    a,b=trim(a),trim(b)
    check(b,"zero polynomial divisor")
    q=[Q(0)]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        k=len(a)-len(b)
        v=a[-1]/b[-1]
        q[k]=v
        a=add(a,[0]*k+[-v*x for x in b])
    return trim(q),a


def value(a,x):
    v=Q(0)
    for c in reversed(a):
        v=v*x+c
    return v


def irreducible(f):
    """Kronecker interpolation. Verifier speed is independent of the complexity proof."""
    n=len(f)-1
    den=lcm(*(Q(c).denominator for c in f))
    h=trim([den*c for c in f])
    for d in range(1,n//2+1):
        xs=[]; divisors=[]
        for x in count():
            t=abs(int(value(h,x)))
            if not t:
                return False
            xs.append(x)
            divisors.append(sorted({s*v for u in range(1,isqrt(t)+1) if t%u==0
                                    for v in (u,t//u) for s in (-1,1)}))
            if len(xs)==d+1:
                break
        mat=[[x**i for i in range(d+1)] for x in xs]
        for ys in product(*divisors):
            g=trim(solve(mat,ys))
            if len(g)>1 and all(c.denominator==1 for c in g) and not divrem(h,g)[1]:
                return False
    return n>=1


class Field:
    def __init__(self,f,interval):
        self.f=trim(f)
        check(irreducible(self.f),"reducible field")
        self.lo,self.hi=map(Q,interval)
        a,b=self.lo,self.hi
        check(a<b and value(self.f,a)*value(self.f,b)<0,"root bracket")
        seq=[self.f,trim([i*c for i,c in enumerate(self.f)][1:])]
        while seq[-1]:
            rem=divrem(seq[-2],seq[-1])[1]
            if not rem:
                break
            seq.append([-x for x in rem])
        def variations(x):
            signs=[value(t,x)>0 for t in seq if value(t,x)]
            return sum(a!=b for a,b in zip(signs,signs[1:]))
        check(variations(a)-variations(b)==1,"ambiguous root")

    def red(self,a):
        return divrem(a,self.f)[1]

    def times(self,a,b):
        return self.red(mul(a,b))

    def eval(self,coeff,x):
        v=[]
        for c in reversed(coeff):
            v=add(self.times(v,x),[c])
        return self.red(v)

    def sign(self,p):
        p=self.red(p)
        if not p:
            return 0
        a,b=self.lo,self.hi
        while True:
            low=high=Q(0)
            for c in reversed(p):
                ends=[z*t+c for z in (a,b) for t in (low,high)]
                low,high=min(ends),max(ends)
            if low>0 or high<0:
                return 1 if low>0 else -1
            mid=(a+b)/2
            val=value(self.f,mid)
            if val==0:
                v=value(p,mid)
                return (v>0)-(v<0)
            if value(self.f,a)*val<0:
                b=mid
            else:
                a=mid

    def embedding(self,source,image):
        check(not self.eval(source.f,image),"embedding polynomial")
        check(self.sign(add(image,[-source.lo]))>0 and
              self.sign(add([-x for x in image],[source.hi]))>0,"embedding root")


def trace_field(K,nodes):
    vals=[]
    for node in nodes:
        op=node[0]
        if op=="rat":
            got=trim([Q(node[1])])
        else:
            ids=node[1:-1]
            check(all(type(i) is int and 0<=i<len(vals) for i in ids),"gate index")
            args=[vals[i] for i in ids]
            got=K.red([Q(c) for c in node[-1]])
            if op=="cbrt":
                check(len(args)==1 and K.times(K.times(got,got),got)==args[0],"cube guard")
            else:
                check(len(args)==2,"arity")
                a,b=args
                if op=="add":
                    check(add(a,b)==got,"addition")
                elif op=="mul":
                    check(K.times(a,b)==got,"multiplication")
                elif op=="div":
                    check(b and K.times(b,got)==a,"division guard")
                else:
                    raise ValueError("unknown gate")
        vals.append(got)
    return vals
