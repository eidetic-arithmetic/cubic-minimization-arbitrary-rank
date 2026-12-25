"""Exact return bounds on quadratic norm terminals and polynomial parameter lines."""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt
from exact import check


@dataclass(frozen=True)
class Quad:
    a: Q
    b: Q
    D: int

    def lift(self,x):
        if isinstance(x,Quad):
            check(x.D==self.D,"different fields")
            return x
        return Quad(Q(x),Q(0),self.D)

    def __add__(self,x):
        x=self.lift(x)
        return Quad(self.a+x.a,self.b+x.b,self.D)

    __radd__=__add__

    def __neg__(self):
        return Quad(-self.a,-self.b,self.D)

    def __sub__(self,x):
        return self+-self.lift(x)

    def __mul__(self,x):
        x=self.lift(x)
        return Quad(self.a*x.a+self.D*self.b*x.b,self.a*x.b+self.b*x.a,self.D)

    __rmul__=__mul__

    def __truediv__(self,x):
        x=self.lift(x)
        conjugate=Quad(x.a,-x.b,self.D)
        norm=(x*conjugate).a
        check(norm!=0,"zero quadratic-field divisor")
        return (self*conjugate)*Q(1,norm)

    def sign(self):
        if self.a*self.b>=0:
            return (self.a+self.b>0)-(self.a+self.b<0)
        ds=self.a*self.a-self.D*self.b*self.b
        return ((ds>0)-(ds<0))*((self.a>0)-(self.a<0))

    def abs(self):
        return self*self.sign()

    def data(self):
        return [str(self.a),str(self.b)]


def laurent(g,seed,direction,D):
    # x+y sqrt(D) = seed * T^direction, T = epsilon^k > 0.
    a,b=seed
    z=Quad(Q(a,2),Q(b,2),D)
    zc=Quad(Q(a,2),Q(-b,2),D)
    root=Quad(0,1,D)
    factors=[{direction:z,-direction:zc},{direction:z/root,-direction:-zc/root}]
    out={}
    for m,c in g.items():
        terms={0:root.lift(c)}
        for i in m:
            nxt={}
            for e,v in terms.items():
                for j,w in factors[i].items():
                    nxt[e+j]=nxt.get(e+j,0)+v*w
            terms=nxt
        for e,v in terms.items():
            out[e]=out.get(e,0)+v
    return {e:v for e,v in out.items() if v.sign()}


def seeds(D,N,unit):
    a,b=unit
    check(D>1 and isqrt(D)**2!=D and a>0 and b>0 and a*a-D*b*b==1,
          "invalid positive norm-one unit")
    if N==0:
        return [(0,0)]
    limit=a+b*(isqrt(D)+1)+abs(N)
    eps=Quad(a,b,D)
    result=[]
    for y in range(-limit,limit+1):
        d=N+D*y*y
        if d<0 or isqrt(d)**2!=d:
            continue
        for x in sorted({-isqrt(d),isqrt(d)}):
            u=Quad(x,y,D).abs()
            if (u-1).sign()>=0 and (eps-u).sign()>0:
                result.append((x,y))
    return result


def advance(point,unit,D,direction):
    x,y=point
    a,b=unit
    b*=direction
    return a*x+D*b*y,b*x+a*y


def pell_return(D,N,unit,guards,modulus=1,allowed=None):
    """Exact decision for all pairs on X²-DY²=N, with supplied wall/score polynomials."""
    check(type(modulus) is int and modulus>0,"compatibility modulus")
    if allowed is not None:
        allowed = {tuple(r) for r in allowed}
        check(all(len(r)==2 and all(type(k) is int and 0<=k<modulus for k in r)
                  for r in allowed),"residue class")
    eps=Quad(*unit,D)
    reports=[]
    for seed in seeds(D,N,unit):
        for direction in (1,-1):
            bound=eps.lift(1)
            tails=[]
            for g in guards:
                coeff=laurent(g,seed,direction,D)
                if not coeff:
                    tails.append(0)
                    continue
                head=max(coeff)
                lead=coeff[head]
                tails.append(lead.sign())
                for j,val in coeff.items():
                    if j!=head:
                        candidate=1+(val/lead).abs()
                        if (candidate-bound).sign()>0:
                            bound=candidate
            K=0
            power=eps.lift(1)
            while (power-bound).sign()<=0:
                power*=eps
                K+=1
            start=tuple(c%modulus for c in seed)
            r=start
            for T in range(1,modulus**2+1):
                r=tuple(c%modulus for c in advance(r,unit,D,direction))
                if r==start:
                    break
            check(r==start,"period overflow")
            x=seed
            first=None
            for k in range(K+T):
                if (allowed is None or tuple(c%modulus for c in x) in allowed) and all(
                        g.at(x)>=0 for g in guards):
                    first=[k,list(x)]
                    break
                x=advance(x,unit,D,direction)
            reports.append(dict(seed=list(seed),direction=direction,period=T,tail_start=K,
                                cauchy=bound.data(),tail_signs=tails,first=first))
    return reports


def polynomial_return(coords,guards,m,allowed):
    """Integral polynomial coordinates on k>=0. Congruence period divides m."""
    check(type(m) is int and m>0 and all(c.denominator==1 and all(i==0 for i in mon)
          for p in coords for mon,c in p.items()),"polynomial frame")
    tests=[g.subst(coords) for g in guards]
    B=Q(1)
    for p in tests:
        if p:
            top=max(p,key=len)
            B=max([B]+[1+abs(c/p[top]) for mon,c in p.items() if mon!=top])
    K=int(B)+1
    for k in range(K+m):
        x=tuple(int(p.at([k])) for p in coords)
        if tuple(a%m for a in x) in allowed and all(g.at(x)>=0 for g in guards):
            return K,k,x
    return K,None,None



def spectral_return(K,A,translation,seed,coords,guards,m,allowed):
    """Certify one affine orbit, k>=0. Keys (lambda,degree) denote k^degree lambda^k.
    Algebraic numbers are tuples of ascending power-basis coefficients.
    Pass the h-step affine recurrence and its residue seed for a powered branch.
    """
    from algebra import add
    from exact import mv
    n=len(seed)
    check(n>0 and m>0 and len(A)==len(translation)==len(coords)==n and
          all(len(row)==n and all(type(v) is int for v in row) for row in A) and
          all(type(v) is int for v in [*seed,*translation]),"affine frame dimensions")
    check(all(len(r)==n and all(type(v) is int and 0<=v<m for v in r) for r in allowed),
          "spectral congruences")
    one=(Q(1),)
    from math import comb

    def merge(out,key,val):
        v=tuple(K.red(add(out.get(key,()),val)))
        if v:
            out[key]=v
        else:
            out.pop(key,None)

    def scalar(c):
        return {(one,0):(Q(c),)} if c else {}

    def times(p,q):
        out={}
        for (r,d),v in p.items():
            for (s,e),w in q.items():
                merge(out,(tuple(K.times(r,s)),d+e),K.times(v,w))
        return out

    for i,p in enumerate(coords):
        shifted={}
        start=()
        for (r,d),v in p.items():
            check(type(d) is int and d>=0 and tuple(K.red(r))==r and K.sign(r)>0 and
                  tuple(K.red(v))==v,"spectral term")
            if not d:
                start=add(start,v)
            for j in range(d+1):
                merge(shifted,(r,j),[c*comb(d,j) for c in K.times(v,r)])
        check(not add(start,[-seed[i]]),"spectral seed")
        rhs=scalar(translation[i])
        for a,other in zip(A[i],coords):
            for key,v in other.items():
                merge(rhs,key,[a*c for c in v])
        check(shifted==rhs,"spectral recurrence")
    signs=[]; J=1
    for g in guards:
        p={}
        for mon,c in g.items():
            val=scalar(c)
            for i in mon:
                val=times(val,coords[i])
            for key,v in val.items():
                merge(p,key,v)
        if not p:
            signs.append(0);continue
        def cmp(a,b):
            return K.sign(add(a,[-c for c in b]))
        def ab(v):
            return [K.sign(v)*c for c in v]
        def power(a,b):
            out=one
            while b:
                if b%2:
                    out=K.times(out,a)
                a=K.times(a,a)
                b//=2
            return out
        bases={r for r,d in p}
        lead=next(r for r in bases if all(cmp(r,s)>=0 for s in bases))
        top=max(d for r,d in p if r==lead)
        head=p[lead,top]
        sign=K.sign(head)
        signs.append(sign)
        lower=[]; small=[]
        for (r,d),v in p.items():
            if r!=lead:
                small=add(small,ab(v))
            elif d!=top:
                lower=add(lower,ab(v))
        while cmp([J*c for c in ab(head)],[2*c for c in lower])<=0:
            J*=2
        if small:
            r=next(r for r in bases if r!=lead and all(s==lead or cmp(r,s)>=0 for s in bases))
            e=max(d for base,d in p if base!=lead)
            while (cmp([c*(1+J)**e for c in r],[c*J**e for c in lead])>=0 or
                   cmp([2*c*J**e for c in K.times(small,power(r,J))],
                       K.times(ab(head),power(lead,J)))>=0):
                J*=2
    state=tuple(seed);first=None
    for k in range(J+m**n):
        if tuple(v%m for v in state) in allowed and all(g.at(state)>=0 for g in guards):
            first=[k,list(state)]
            break
        state=tuple(v+b for v,b in zip(mv(A,state),translation))
    return dict(tail_start=J,tail_signs=signs,first=first,bound=J+m**n-1)
