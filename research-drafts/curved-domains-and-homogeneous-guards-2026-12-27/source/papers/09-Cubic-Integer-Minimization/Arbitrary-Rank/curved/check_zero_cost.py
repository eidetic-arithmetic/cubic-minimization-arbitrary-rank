"""Exact checks for Zero-Cost.tex. Run with Python >=3.10 and assertions enabled."""
from itertools import product
from random import Random

def sq(values):
    return sum(n*n for n in values)

def evaluate(a, *, x=None, corrupt=None, slack=0, fake=None, active=True):
    # Two ordinary slots y,z and a flag. The circuit is y^2-2z^2=1.
    assert len(a)==3
    d=len(a)+1
    k=sq(a)
    if x is None:
        x=k*k
    radix=32*x
    b=[1,*a,k]
    v={('b',i):b[i] for i in range(d+1)}
    c={(i,j):('c',i,j) if i else ('b',j)
       for i in range(d+1) for j in range(1,d+1)}
    for (i,j),u in c.items():
        v[u]=b[i]*b[j]
    if fake:
        v[c[fake[0],fake[1]]]+=fake[2]
    row=[]
    for i in range(d+1):
        prev=('b',i)
        for j in reversed(range(2*d)):
            h=('h',i,j)
            digit=c[i,j//2+1] if j%2==0 else None
            v[h]=radix*v[prev]+v.get(digit,0)
            row.append((h,digit,prev,32))
            prev=h
    row.append((c[d,d],None,('b',0),1))
    assert len(v)==3*d*d+3*d+1
    M=v['h',0,0]
    assert M==radix**(2*d)+sum(radix**(2*i)*b[i+1] for i in range(d))
    t=x*x+M*M+slack
    p={u:M*i for u,i in v.items()}
    U={u:x*i for u,i in v.items()}
    V={u:x*i for u,i in p.items()}
    W={u:M*i for u,i in p.items()}
    tables=(v,p,U,V,W)
    if corrupt:
        i,u,err=corrupt
        tables[i][u]+=err
    raw=completed=0
    for j in v:
        raw+=t*(v[j]**2+p[j]**2)+sq([U[j],V[j],p[j],W[j]])-2*(
            x*(U[j]*v[j]+V[j]*p[j])+M*(p[j]*v[j]+W[j]*p[j]))
        completed+=slack*(v[j]**2+p[j]**2)+sq(
            [U[j]-x*v[j],V[j]-x*p[j],p[j]-M*v[j],W[j]-M*p[j]])
    assert raw==completed
    tests=[]
    for h,g,s,m in row:
        tests.extend((v[h]-v.get(g,0)-m*U[s],p[h]-p.get(g,0)-m*V[s]))
    for i in range(d+1):
        tests.extend((v['h',i,0]-p['b',i],p['h',i,2*d-1]-32*U['h',i,0]))
    def trace(w):
        return w['b',d]-sum(w[c[i,i]] for i in range(1,d))
    # max row l1 norm for G = max(4,2,d)
    tests += [trace(v),trace(U),U[c[1,1]]-2*U[c[2,2]]-U['b',0],
              U['b',3]-U['b',0]]
    N=sq(v['b',i] for i in range(1,d+1))+sq(
        v[key] for (i,j),key in c.items() if i and (i,j)!=(d,d))
    E=raw+sq(tests)
    K=256*(1+max(4,d))
    B=K*K*E+N-v['b',d]-2*x-2*x*v['b',d]
    assert B>=0
    if 4*B<=4*abs(x)+N and x:
        assert v['b',3]==1 and v['b',1]**2-2*v['b',2]**2==1
        assert x==v['b',d]**2 and B==K*K*E
        assert all(v[key]==v['b',i]*v['b',j] for (i,j),key in c.items())
    if not x:
        assert 2*B>=N
    if active and corrupt is None and not slack and not fake:
        assert B==0 and E==0
    return B,K,list(v),x

def pell_tables():
    rng=Random(9327)
    y,z=1,0
    count=0
    for step in range(12):
        assert y*y-2*z*z==1
        a=(y,z,1)
        B,K,slots,x=evaluate(a)
        assert B-y==-y
        assert evaluate(a,slack=1)[0]>x
        # Positive errors need not vanish even when B < X.
        assert evaluate(a,corrupt=(4,('b',0),1))[0]==K*K
        for i in range(5):
            for u in rng.sample(slots[1:],5):
                for err in (-1,1):
                    assert evaluate(a,corrupt=(i,u,err))[0]>0
                    count+=1
        # Coherent row perturbations with exact columns.
        for i,j in [(1,2),(2,3),(4,4),(1,1)]:
            assert evaluate(a,fake=(i,j,1))[0]>0
        y,z=3*y+4*z,2*y+3*z
    assert evaluate((0,0,0),active=False)[0]==0
    for x in [-2**100,-1,0,1,2**100]:
        assert evaluate((1,0,1),x=x,active=False)[0]>0
    return count

def bounds():
    # Work in integer error units, with the smallest possible K.
    count=0
    for x in [*range(1,201),2**16,2**63+1,2**128]:
        for d in [2,3,5,12]:
            K=256
            R=32*x
            assert 3*(5*x)**2>4*(3*x+3*x*5*x)
            assert 2*(5*K*x+33*5*x)<K*(R-1)
            assert 2*(35+32*x)*5*x<K*R**(2*d)
            assert 34*5*x<32*K*x and 25*x*x+5*x<R*R
            count+=1
    for k,c in product(range(-40,41),repeat=2):
        N=k*k+c*c
        assert 2*(N-k+256**2*(k-c)**2)>=N
        count+=1
    return count

def prices():
    # Two moving integral coefficients against the tagged outputs.
    count=0
    for e,n,j in product(range(20),range(20),range(1,101)):
        U,V,J=e*e*j,e*j,j
        price=U-2*n*V+(n*n-1)*J
        assert price==((e-n)**2-1)*j and (price<0)==(n==e)
        count+=1
    return count

def four_and_clocks():
    count=0
    for X,M,u,s in product(range(-9,10),range(-8,9),range(-23,24),[0,1,3]):
        t=X*X+M*M+s
        f=t*(X*X+4*M*M+1)-6*X*M*u+u*u-X*X-M*M-X
        assert f==(X*X-2*M*M)**2+(u-3*X*M)**2-X+s*(X*X+4*M*M+1)
        count+=1
    X,M=1,0
    for _ in range(50):
        X,M=3*X+4*M,2*X+3*M
        u=3*X*M
        assert (X*X+M*M)*(X*X+4*M*M)-6*X*M*u+u*u-X==1-X
    for e,r,i,j in product(range(9),range(1,12),range(5),range(13)):
        den=e+1
        J=r+i+j+1
        U,V,I=r*r*J,r*J,i+1
        charge=U-2*den*V+den*den*(J+I)
        assert charge==(r-den)**2*J+den*den*I
        assert (charge==den*den*I)==(r==den)
    return count

def one_free():
    # Test the identity with a nonsymmetric Y, and the size equations.
    rng=Random(384)
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y,strict=True))
    def test(x,Y,u,W,H,U):
        n=len(x)
        v=x+Y
        w=u+W
        A,D=sq(x),sq(Y)
        q2=[sum((Y[i*n+j]+Y[j*n+i])*x[j] for j in range(n))
            for i in range(n)]+[a*b for a in x for b in x]
        raw=H*(1+sq(v))-sq(v+w)+U**2-2*U*dot(v,w)+3*sq(w)-3*dot(w,q2)
        # Four times the sum of squares.
        sos=4*((H-sq(v+w))*(1+sq(v))+(U-dot(v,w))**2)
        sos+=4*(sq(v)*sq(w)-dot(v,w)**2)
        sos+=3*sq(2*a-b for a,b in zip(w,q2,strict=True))
        sos+=(A-2*D)**2+3*(4*A*D-sq(q2[:n]))
        assert 4*raw==sos and raw>=0
        return raw
    for _ in range(500):
        n=rng.randint(2,8)
        x,Y,u,W=([rng.randint(-20,20) for _ in range(m)] for m in (n,n*n,n,n*n))
        test(x,Y,u,W,sq(x+Y+u+W)+rng.randrange(3),rng.randint(-500,500))
    for p in product(range(-4,5),repeat=3):
        K=1+sq(p)
        h=[1,*p,*p,K,K-1]
        n=len(h)
        x=[2*K*i for i in h]
        Y=[i*j for i in h for j in h]
        u=[2*K*K*i for i in x]
        W=[2*K*K*i for i in Y]
        H=sq(x+Y+u+W)
        U=dot(x+Y,u+W)
        assert test(x,Y,u,W,H,U)==0
        assert W[0]==sum(Y[::n+1])==2*K*K
        assert x[0]==2*Y[(n-2)*n]
        assert all(W[i*n]==W[(i+3)*n] for i in range(1,4))
        assert W[(n-2)*n]==W[0]+sum(W[i*n+i] for i in range(1,4))
        assert W[(n-1)*n]==W[(n-2)*n]-W[0]
        W[0]+=1
        assert test(x,Y,u,W,sq(x+Y+u+W),U)>0
    return 500,729

if __name__=='__main__':
    print('Pell lifts and perturbed entries',pell_tables())
    print('error and zero-base bounds',bounds())
    print('tagged output prices',prices())

    print('four-variable cubic identities',four_and_clocks())
    print('one-free random identities and exact lifts',one_free())
