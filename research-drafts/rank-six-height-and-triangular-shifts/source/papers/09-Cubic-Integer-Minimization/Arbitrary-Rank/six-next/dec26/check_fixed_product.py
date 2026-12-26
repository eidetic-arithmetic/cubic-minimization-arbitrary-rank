"""Exact degree-21 certificate on the product branch of the fixed triangle.

Use leancap-run python3 -B check_fixed_product.py with NumPy, SciPy, SymPy,
Numba and python-flint.  The blocked modular solver proposes 12 integer
vectors. The actual proof checks every integer dot product independently
with FLINT and finishes with a small rank test in a prime field.
"""

import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"

from collections import defaultdict
from functools import cache
from math import comb, prod, lcm
from time import time

from flint import nmod_mat, fmpz_mat
import numba
import numpy as np
import scipy.sparse as sp
import sympy as S


def sections(n):
    cols = defaultdict(list)
    for a in range(n+1):
        for b in range(1 if a else n+1):
            for c in range(1 if a>=2 else n-a-b+1):
                for d in range(min(n-a-b-c, 2)+1):
                    for e in range(1 if b>=3 else n-a-b-c-d+1):
                        for f in range(n-a-b-c-d-e+1):
                            cols[(a+2*b+c+2*d+2*e)%3].append((a,b,c,d,e,f))
    return cols


def weight(t):
    return 2*t[0]+3*sum(t[1:])

def choose(n,k):
    return comb(n,k) if n>=0 else (-1)**k*comb(k-n-1,k)

def local_equations(k):
    s,x,y,v,w,d = S.symbols("s x y v w d")
    X,Y,V,W=1-s/3+x,1+s/3+y,1+s/6+v,1+w
    L=1-s/2
    c=S.Rational(k,36)+S.Rational(3,8)
    F=(-1+3*s-c*s**3+X**3+Y**3+W**3+2*V**3-3*(L*W/X+(1+s/2)*Y)*V)*X**3+2*L**3
    F=S.Poly(S.cancel(F),s,x,y,v,w,d)
    G=S.Poly((X**3-L**2)*(X*Y-W)-d*X**2*s**3,s,x,y,v,w,d)
    assert all(weight(t[:5])>=6 for poly in (F,G) for t,a in poly.terms())
    assert F.coeff_monomial(v**2)==6 and G.coeff_monomial(x**2)==3
    return [[(t,-a/coeff) for t,a in pol.terms() if t!=idx] for pol,coeff,idx in [(F,6,(0,0,0,2,0,0)),(G,3,(0,2,0,0,0,0))]]

def terms(w):
    for i in range(w//2+1):
        for j in range(min(1,(w-2*i)//3)+1):
            for k in range((w-2*i-3*j)//3+1):
                for l in range(min(1,(w-2*i-3*j-3*k)//3)+1):
                    for r in range((w-2*i-3*j-3*k-3*l)//3+1):
                        yield (i,j,k,l,r)

@numba.njit
def invmod(a,p):
    b,c=1,0
    f,g=a,p
    while g:
        q=f//g
        b,c=c,b-q*c
        f,g=g,f-q*g
    return b%p

@numba.njit
def pivots(K,p):
    a,b=K.shape
    x=np.arange(a)
    z=np.empty(a,np.int64)
    r=0
    for j in range(b):
        best=r
        while best<a and K[best,j]==0:best+=1
        if best==a:continue
        if best!=r:
            x[best],x[r]=x[r],x[best]
            for k in range(j,b):
                K[r,k],K[best,k]=K[best,k],K[r,k]
        f=invmod(K[r,j],p)
        for i in range(r+1,a):
            val=(K[i,j]*f)%p
            if val:
                for k in range(j,b):
                    K[i,k]=(K[i,k]-val*K[r,k])%p
        z[r]=j
        r+=1
        if r==a:break
    return x[:r],z[:r]

@numba.njit
def mod(a,p):
    for i in range(a.shape[0]):
        for j in range(a.shape[1]):
            x=a[i,j]
            a[i,j]=x-p*np.floor(x/p)


def factor(M,cs,lens,p,block=144):
    """Eliminate in blocks, ordered by descending power of the small parameter."""
    total=0
    free=np.arange(0,dtype=np.int64)
    i=0
    log=[]
    piv=[]
    for d,q in enumerate(lens):
        prev=lens[d-1] if d else 0
        free=np.concatenate((free,np.arange(prev,q)))
        end=i
        while end<len(cs) and sum(cs[end])<=d:end+=1
        while i<end:
            j=min(end,i+block)
            rr,cc=pivots(M[i:j,free].astype(np.int64),p)
            rows=i+rr
            sel=free[cc]
            free=np.delete(free,cc)
            piv.extend(rows)
            if len(sel):
                inv=nmod_mat(M[np.ix_(rows,sel)].astype(np.int64).tolist(),p).inv()
                val=np.asarray([[int(x) for x in row] for row in inv.tolist()],dtype=np.float64)
                extra=val @ M[np.ix_(rows,free)]
                mod(extra,p)
                new=M[j:,free] - M[j:,sel] @ extra
                mod(new,p)
                M[j:,free]=new
                log.append((rows,sel,free.copy(),val,extra))
            total+=len(rows)
            i=j
    fp=np.setdiff1d(np.arange(len(cs)),np.asarray(piv))
    lower=[]
    for rows,sel,fr,val,extra in log:
        below=np.asarray([a for a in piv if a>max(rows)],dtype=np.int64)
        lower.append((below,M[np.ix_(below,sel)].copy()))
    return log,lower,fp


def solve(y,log,lower,fp,n,p,check=True):
    y=y.copy()
    for rows,sel,fr,val,extra in log:
        Y=y[:,sel].copy()
        mod(Y,p)
        y[:,fr]-=Y @ extra
    if check:
        last=y[:,log[-1][2]].copy()
        mod(last,p)
        assert not np.count_nonzero(last)
    out=np.zeros((len(y),n),np.float64)
    for (rows,sel,fr,val,extra),(below,B) in zip(reversed(log),reversed(lower)):
        tmp=y[:,sel] - out[:,below] @ B
        mod(tmp,p)
        tmp=tmp @ val
        mod(tmp,p)
        out[:,rows]=tmp
    return out


def scaled(k):
    """Rules for theta^2 and xi^2 in integral local coordinates."""
    polynomials = local_equations(k)
    scale = [36,6,6,3,6,S.Rational(1,12)]
    out=[]
    for pol,axis in zip(polynomials,[3,1]):
        r=[]
        for t,a in pol:
            x=a*prod(s**i for s,i in zip(scale,t)) / scale[axis]**2
            assert x.q==1,(x,t)
            r.append((t,int(x)))
        out.append(r)
    assert {t:a for t,a in out[1] if weight(t[:5])==6} == {(3,0,0,0,0,1):36,(0,1,1,0,0,0):-1,(0,1,0,0,1,0):1}
    return out


def exact_powers(rows,k):
    """Reduce powers xi^i theta^l through weight 43 by coefficient recurrence."""
    f,g=scaled(k)
    n=max(weight(t) for t in rows)//3
    index={t:3*i for i,t in enumerate(rows)}
    vals=[[[0]*(3*len(rows)) for _ in range(n+1-i)] for i in range(n+1)]
    for a,b,c,d,e in sorted(rows,key=weight):
        base=index[a,b,c,d,e]
        if a+c+e==0:vals[b][d][base]=1
        for h in range((2*a+3*(b+c+d+e))//3,1,-1):
            for l in range(h+1):
                i=h-l
                if i<=1 and l<=1:continue
                eq=g if i>=2 else f
                x,y=(i-2,l) if i>=2 else (i,l-2)
                v0,v1,v2=0,0,0
                for (aa,bb,cc,dd,ee,ff),co in eq:
                    if a<aa or c<cc or e<ee or x+y+bb+dd>n:continue
                    idx=index[a-aa,b,c-cc,d,e-ee]
                    v=vals[x+bb][y+dd]
                    if ff:
                        v0+=co*18*v[idx+2]
                        v1+=co*v[idx]
                        v2+=co*v[idx+1]
                    else:
                        v0+=co*v[idx]
                        v1+=co*v[idx+1]
                        v2+=co*v[idx+2]
                vals[i][l][base:base+3]=v0,v1,v2
    return [[np.asarray(v,dtype=object) for v in r[:3]] for r in vals]

@cache
def unshift(a,b,d):
    out=[1]+[0]*21
    for deg,c in zip((a,b,d),(-12,-18,6)):
        coeff=[choose(deg,k)*c**k for k in range(22)]
        out=[sum(out[i]*coeff[k-i] for i in range(k+1)) for k in range(22)]
    return out


def integer_matrix(n=21,k=9,ch=0):
    """Take one global monomial per row and include its weight-43 jet."""
    cs=sorted(sections(n)[ch],key=lambda c:(sum(c),c))
    rows=sorted(terms(2*n+1), key=lambda t:(weight(t)>2*n,-t[0]))
    powers=exact_powers(rows,k)
    index={t:3*i for i,t in enumerate(rows)}
    lens=np.asarray([sum(t[0]>=n-i and weight(t)<=2*n for t in rows)*3 for i in range(n+1)])
    def shift(axis):
        tmp=[]
        for i,t in enumerate(rows):
            u=list(t)
            u[axis]+=1
            key=tuple(u)
            if key in index:
                tmp.extend((index[key]+h,3*i+h) for h in range(3))
        return tuple(np.asarray(v) for v in zip(*tmp))
    S0,S2,S4=[shift(i) for i in (0,2,4)]
    N=3*len(rows)
    T=np.zeros((len(cs),N),dtype=object)
    loc=defaultdict(list)
    for i,(a,b,c,d,e,f) in enumerate(cs):
        loc[a,b,c,d,e].append(i)
    basis=defaultdict(list)
    for a,b,c,d,e in loc:basis[a,b,d].append((c,e))
    def build(c,e,z,rs):
        if (c,e) in rs:
            positions=loc[a,b,c,d,e]
            q=(-c-2*d-e)%3
            val=z
            if q:
                arr=np.roll(z.reshape(-1,3),q,axis=1)
                arr[:,:q]*=18
                val=arr.reshape(-1)
            T[positions[-1]]=val
            for u in reversed(range(len(positions)-1)):
                T[positions[u],S0[0]]=T[positions[u+1],S0[1]]
        if any(i==c and h>e for i,h in rs):
            val=z.copy()
            val[S4[0]]+=z[S4[1]]*6
            build(c,e+1,val,rs)
        if e==0 and any(i>c for i,h in rs):
            val=z.copy()
            val[S2[0]]+=z[S2[1]]*6
            val[S0[0]]+=z[S0[1]]*12
            build(c+1,0,val,rs)
    for a,b,d in basis:
        seed=np.zeros(N,dtype=object)
        for i in range(len(powers)):
            for l in range(min(d+1,len(powers[i]))):
                mul=choose(a-b,i)*choose(d,l)*6**i*3**l
                if not mul:continue
                out=np.zeros(N,dtype=object)
                z=powers[i][l]
                coeff=unshift(a-b-i,b,d-l)
                for m in reversed(range((2*n+1-3*(i+l))//2+1)):
                    if m!=(2*n+1-3*(i+l))//2:
                        tmp=np.zeros_like(out)
                        tmp[S0[0]]=out[S0[1]]
                        out=tmp
                    if coeff[m]:out+=z*coeff[m]
                seed+=out*mul
        build(0,0,seed,set(basis[a,b,d]))
    return T,cs,rows,lens


def split_integer(T,p):
    # T: C x R, split into centered base p digits, held as sparse R x C.
    slabs=[]
    for i in range(0,T.shape[1],160):
        x=T[:,i:i+160].T.copy()
        first=np.flatnonzero(x)
        a,b=np.unravel_index(first,x.shape)
        data=x[a,b]
        parts=[]
        while len(data):
            nxt=(data+p//2)//p
            val=(data-nxt*p).astype(np.float64)
            M=sp.csr_matrix((val,(a,b)),shape=x.shape)
            M.eliminate_zeros()
            parts.append(M)
            keep=np.flatnonzero(nxt)
            data=nxt[keep];a=a[keep];b=b[keep]
        slabs.append((parts,x.shape))
    depth=max(len(parts) for parts,_ in slabs)
    return [sp.vstack([parts[j] if j<len(parts) else sp.csr_matrix(shape) for parts,shape in slabs],format='csr') for j in range(depth)]


def rational(x,M):
    a,b=M,x%M
    y,z=0,1
    while 2*b*b>=M:
        q=a//b
        a,b=b,a-q*b
        y,z=z,y-q*z
    if 2*z*z>=M:return None
    return (b,z) if z>0 else (-b,-z)


def lift(digits,cs,lens,p,max_steps=1600):
    """Find candidates. Only the separate exact checks certify these rows."""
    n=len(cs)
    m=lens[-1]
    M=digits[0].T.toarray(order='C')
    mod(M,p)
    log,lo,fp=factor(M,cs,lens,p)
    print('nullity',len(fp),time()-start,flush=True)
    assert len(fp)==12
    X=solve(-digits[0][:,fp].T.toarray(),log,lo,fp,n,p)
    X[:,fp]=np.eye(len(fp))
    del M
    parts=np.zeros((len(digits)+1,m,len(fp)),dtype=np.float64)
    coeffs=[]
    for step in range(1,max_steps+1):
        X=np.ascontiguousarray(X)
        coeffs.append(X.astype(np.uint16))
        Y=np.ascontiguousarray(X.T)
        for i,A in enumerate(digits):
            parts[i]-=A@Y
        assert np.max(abs(parts))<2**52
        assert not np.count_nonzero(parts[0]%p)
        parts[1]+=parts[0]/p
        parts[:-1]=parts[1:]
        parts[-1]=0
        # carry until all coordinates are small
        for i in range(len(digits)):
            carried=np.rint(parts[i]/p)
            parts[i]-=carried*p
            parts[i+1]+=carried
        if step%20==0:
            residue=0
            for a in reversed(coeffs):
                residue=residue*p+int(a[0,0])
            den=rational(residue,p**step)
            print('step',step,'time',time()-start,'first',None if not den else (den[0].bit_length(),den[1].bit_length()),flush=True)
            if den and max(abs(den[0]),den[1])<p**(step//2-2):
                out=try_reconstruct(coeffs,p,len(digits),n)
                if out is not None:return out
        X=solve(parts[0].T,log,lo,fp,n,p)
    raise ValueError("More lifting precision required")


def try_reconstruct(coeffs,p,depth,n):
    M=p**len(coeffs)
    limit=M//(n*p**depth)
    answers=[]
    for i in range(coeffs[0].shape[0]):
        v=np.zeros(n,dtype=object)
        for a in reversed(coeffs):
            v=v*p+a[i].astype(object)
        D=1
        for j,r in enumerate(v):
            z=r*D%M
            if min(z,M-z)<limit: continue
            q=rational(int(r),M)
            if q is None: return None
            D=lcm(D,q[1])
            if D>=limit:return None
        row=[(int(z)*D+M//2)%M-M//2 for z in v]
        if max(map(abs,row))>=limit:return None
        print('candidate',i,'den',D.bit_length(),'max',max(map(abs,row)).bit_length(),flush=True)
        answers.append(row)
    return answers


def allowed(x,z):
    return x>=5 or (x>=3 and z>=1) or (x>=2 and z>=3) or (x>=1 and z>=5) or z>=8


def homogeneous(d):
    return [(x,z,d-x-z-l,l) for l in (0,1) for x in range(d-l+1) for z in range(d-l+1-x)]


def support_check(lead,rows,p):
    """Homogenize in xi, z, eta, theta and test the monomial ideal over Z[delta]."""
    delta=pow(18,pow(3,-1,p-1),p)
    assert pow(delta,3,p)==18
    forms=[]
    for h in range(lead.nrows()):
        result=defaultdict(int)
        for a,(s,x,y,v,w) in enumerate(rows):
            assert s%3==2
            q=(s-2)//3
            for r in range(3):
                c=int(lead[h,3*a+r])
                if not c:continue
                e=6-q+r
                c*=36**(6-q)*18**(e//3)
                for i in range(w+1):
                    for j in range(w+1-i):
                        key=(x+q+i,q+j,y+w-i-j,v,e%3)
                        result[key]+=c*comb(w,i)*comb(w-i,j)*(-1)**j
        form=defaultdict(int)
        for (x,z,y,v,r),c in result.items():
            assert x+z+y+v==13 and v<=1
            if c:
                assert allowed(x,z),(h,x,z,y,v,r)
                form[(x,z,y,v)]+=c*delta**r
        forms.append({k:c%p for k,c in form.items() if c%p})
    return forms,delta


def product_check(lead,rows,p=65519):
    forms,delta=support_check(lead,rows,p)
    print('support verified',time()-start,flush=True)
    theta2={(2,0,0,0):-12,(1,0,1,0):-6,(1,1,0,0):6+15*pow(delta,-1,p),
            (0,0,2,0):-4,(0,1,1,0):4,(0,2,0,0):-2,(0,0,1,1):2,(0,1,0,1):-1}
    target=[t for t in homogeneous(19) if allowed(t[0],t[1])]
    idx={t:i for i,t in enumerate(target)}
    assert len(target)==364
    products=[]
    for form in forms:
        for a,b,c,d in homogeneous(6):
            out=[0]*len(target)
            for (x,z,y,v),co in form.items():
                if v+d<=1:
                    out[idx[x+a,z+b,y+c,v+d]]+=co
                else:
                    for (i,j,k,l),num in theta2.items():
                        out[idx[x+a+i,z+b+j,y+c+k,l]]+=co*num
            products.append(out)
    assert len(products)==588
    rank=nmod_mat(products,p).rank()
    print('product rank',rank,time()-start,flush=True)
    assert rank==364


def certificate():
    n,p=21,65519
    assert S.isprime(p)
    T,cs,rows,lens=integer_matrix(n)
    m=lens[-1]
    assert T.shape==(8693,9810) and m==9222
    print("integer matrix constructed",time()-start,flush=True)
    digits=split_integer(T[:,:m],p)
    out=lift(digits,cs,lens,p)
    del digits
    A=fmpz_mat(out)
    for i in range(0,m,160):
        chunk=fmpz_mat(T[:,i:min(m,i+160)].tolist())
        assert (A*chunk).is_zero()
    print("all 12 integer kernel vectors checked over Z",time()-start,flush=True)
    lead=A*fmpz_mat(T[:,m:].tolist())
    product_check(lead,rows[m//3:],p)


if __name__=="__main__":
    start=time()
    certificate()
