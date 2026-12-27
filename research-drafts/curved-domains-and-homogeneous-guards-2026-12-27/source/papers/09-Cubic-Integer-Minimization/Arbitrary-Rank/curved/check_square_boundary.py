"""Exact regressions for One-or-Two-Squares.tex. Standard Python 3.10+."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

def norm(xs):
    return sum(x*x for x in xs)

def rank_one():
    # A varying kernel. Restricting to the obvious polynomial columns
    # (1,0), (-j,2) loses the other coset on every odd j.
    for j in range(1,101):
        assert min((2*x+j*y-1)**2 for y in [0,1] for x in
                   [round(Q(1-j*y,2))]) == (j+1)%2
        assert (Q(j,2)-Q(1,j+2))//1 == j//2-(j%2==0)
    # Endpoint descent without the residue split is false.
    for j in range(1,200,2):
        f = lambda t: (2*round(Q(t,2))-t)**2
        assert (f(j*j), f(j*j+1)) == (1,0)
    # Rounding cheap coordinates before expensive ones can lose:
    # (z-j*y)^2 + j^2*(y-1/3)^2. Real centre z=j/3.
    for j in range(3,101,3):
        assert min((j//3-j*y)**2+j*j*(Q(y)-Q(1,3))**2
                   for y in (0,1)) > Q(j*j,9)
    # Endpoint matrix [[s,x],[x,1]], s=x^2. Balanced corner rounding
    # for an extremely long w direction and a nonzero linear term.
    count = 0
    for x, jump, sign in product(range(4,45), (1,2,101), (-1,1)):
        s = x*x
        t = s+jump
        w = sign*t**8+Q(t,5)
        u = round(-x*w-t*x-Q(t,7))+Q(t,7)
        V,U = w/t,u/t
        def obj(h,v,z):
            return (2*h**3 + h*v*v+2*x*v*z+z*z+2*h*x*z
                    +2*x*x*v+3*x*x*h+x**3)
        diff = obj(t,w,u)/t**2-obj(s,s*V,s*U)/s**2
        assert diff == jump*(2+V**2-(3*x*x+2*x*x*V)/(s*t)
                             -Q((s+t)*x**3,(s*t)**2))
        a,b = (s*V-Q(s,5))%1,(s*U-Q(s,7))%1
        avg = sum(obj(s,s*V-a+i,s*U-b+k)*pi*pk
                  for i,pi in enumerate((1-a,a)) for k,pk in enumerate((1-b,b)))
        assert avg-obj(s,s*V,s*U) == s*a*(1-a)+b*(1-b)
        count += 1
    return count

def instance(a,X):
    # For these tests the system is a_1 = a_2^2 and all other digits free.
    d=len(a)
    v={'one':1, **{('a',i):x for i,x in enumerate(a,1)}}
    B=['one']+[('a',i) for i in range(1,d+1)]
    for i,j in product(range(1,d+1),repeat=2):
        v['c',i,j]=v[B[i]]*v[B[j]]
    D=list(v)
    edges=[]
    for u in D:
        v['l',u]=X*v[u]
        edges.append((('l',u),None,u))
    for i,b in enumerate(B):
        prev=b
        for k in reversed(range(d)):
            digit=('c',i,k+1) if i else B[k+1]
            h=('h',i,k)
            v[h]=X*v[prev]+v[digit]
            edges.append((h,digit,prev))
            prev=h
    M=v['h',0,0]
    assert M == X**d+sum(x*X**j for j,x in enumerate(a))
    assert len(v)==3*d*d+3*d+2
    p={k:M*y for k,y in v.items()}
    U={k:X*y for k,y in v.items()}
    V={k:X*y for k,y in p.items()}
    W={k:M*y for k,y in p.items()}
    K=32*(d+1)
    def value(n,slack=0):
        t=X*X+M*M+slack
        raw=true=0
        for k in v:
            raw+=t*(v[k]**2+p[k]**2)-2*(X*(U[k]*v[k]+V[k]*p[k])
                    +M*(p[k]*v[k]+W[k]*p[k]))+norm([U[k],V[k],p[k],W[k]])
            true+=slack*(v[k]**2+p[k]**2)+norm([U[k]-X*v[k],V[k]-X*p[k],
                                                p[k]-M*v[k],W[k]-M*p[k]])
        assert raw==true
        R=[v[k] for k in D[1:]]
        for h,c,b in edges:
            R.extend([v[h]-v.get(c,0)-U[b],p[h]-p.get(c,0)-V[b]])
        for i,b in enumerate(B):
            R.extend([v['h',i,0]-p[b],p['l',b]-U['h',i,0]])
        R.extend([v['l',B[1]]-v['l',('c',2,2)],v['l',B[1]]-n*v['l','one']])
        return K*K*(raw+norm(R))-X
    C=K*K*norm(v[k] for k in D[1:])
    assert value(a[0]) == C-X
    assert value(a[0]+1) == C-X+K*K*X*X
    assert value(a[0],1) == C-X+K*K*(norm(v.values())+norm(p.values()))
    # A spare error of 1 survives at low cost, a false digit cannot.
    W['one']+=1
    assert value(a[0]) == C-X+K*K
    W['one']-=1
    if X>0:
        for table,k in ((v,('h',1,0)), (p,('a',1)), (v,('c',2,2)),
                        (v,('l',B[1])),(v,('l','one'))):
            table[k]+=1
            assert value(a[0])>X
            table[k]-=1
    return C

def adversary():
    # Give each residual its full individual allowance, discarding
    # the global energy condition. Search both signs of every error.
    count=0
    for d in (2,3,6,12):
        K=32*(d+1)
        for X in [*range(1,81),K*K//2-1,K*K//2,K*K,2**128+51]:
            b=isqrt(2*X)//K
            lo=X**d-(3*d+2)*b*X**(d-1)
            assert 2*lo>X**d and lo>(X+4)*b and X>max(3*b,b+b*b)
            count+=1
    # At a nontrivial error allowance, exhaustive local commutator test.
    for b in (1,2,3):
        X=(96*b)**2//2
        M=X**2-8*b*X
        for errors in product(range(-b,b+1),repeat=5):
            a,c,e,f,g=errors
            assert abs(a-c+e+f+X*g)<M
            count+=1
    return count

if __name__=='__main__':
    print('singular endpoint comparisons',rank_one())
    print('error envelopes and local perturbations',adversary())
    count=0
    for k,z in product(range(-3,4), ((),(-3,), (2,0,-1))):
        a=(k*k,k)+z
        C=instance(a,0)
        for y in (-2**100,-1,0,1,2**100,C+1):
            assert instance(a,C-y)==C
            count+=1
    print('polynomial section evaluations',count)
