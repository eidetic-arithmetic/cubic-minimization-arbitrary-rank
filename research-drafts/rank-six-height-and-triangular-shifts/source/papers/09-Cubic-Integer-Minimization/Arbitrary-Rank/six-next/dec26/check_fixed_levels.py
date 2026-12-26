"""Degree-21 product certificates at all necessary levels on the fixed grid.

Run with leancap-run python3 -B check_fixed_levels.py [k], where k = 36f.
The small-basis lift uses the same integer matrix as check_fixed_product.py.
All kernel identities and support tests are checked over the integers.
"""

from math import lcm
from random import Random
import sys
from time import time

from check_fixed_product import (
    S, np, fmpz_mat, nmod_mat, allowed, factor, homogeneous, integer_matrix,
    mod, rational, solve, split_integer, support_check,
)


def lift(digits,cs,lens,p,max_steps=360):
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
        if step==90 or step%180==0:
            out=short_rows(coeffs,p,len(digits),n)
            print("lifted",step,"digits",time()-start,flush=True)
            if out is not None:
                return out
        X=solve(parts[0].T,log,lo,fp,n,p)
    raise ValueError("More lifting precision required")


def short_rows(coeffs,p,depth,n):
    """Seek a basis with small integer coefficients on a coordinate projection."""
    M=p**len(coeffs)
    limit=M//(n*p**depth)
    h=coeffs[0].shape[0]
    m=24
    sample=Random(2181).sample(range(n),m)
    v=np.zeros((h,m),dtype=object)
    for a in reversed(coeffs):
        v=v*p+a[:,sample].astype(object)
    block=[]
    for i in range(h):
        block.append([int(i==j) for j in range(h)]+v[i].tolist())
    for i in range(m):
        block.append([0]*h+[M*int(i==j) for j in range(m)])
    L=fmpz_mat(block).lll()
    reduced=L.tolist()[:h]
    print("sample bits",max(abs(int(z)).bit_length() for row in reduced for z in row),flush=True)
    if max(abs(int(z)) for row in reduced for z in row)>=limit:
        return None
    A=fmpz_mat([row[:h] for row in reduced])
    if not A.det()%p:
        print("singular projected basis",flush=True)
        return None
    v=np.zeros((h,n),dtype=object)
    for a in reversed(coeffs):
        v=v*p+a.astype(object)
    B=(A*fmpz_mat(v.tolist())).tolist()
    # Clear denominators that were invisible in the small coordinate projection.
    Y=[]
    for i,row in enumerate(B):
        D=1
        for x in row:
            r=int(x)%M
            if abs((D*r+M//2)%M-M//2)<limit:
                continue
            q=rational(r,M)
            if q is None:
                print('more digits needed at row',i,flush=True)
                return None
            D=lcm(D,q[1])
            if D>=limit:
                print('large denominator at row',i,flush=True)
                return None
        y=[(D*int(x)+M//2)%M-M//2 for x in row]
        if max(map(abs,y))>=limit:
            return None
        Y.append(y)
    print("coefficient bits",max(abs(x).bit_length() for row in Y for x in row),flush=True)
    return Y


def product_check(lead,rows,k,p=65519):
    forms,delta=support_check(lead,rows,p)
    print('support verified',time()-start,flush=True)
    theta2={(2,0,0,0):-12,(1,0,1,0):-6,(1,1,0,0):6+(2*k+27)*pow(3*delta,-1,p),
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


def certificate(k):
    n,p=21,65519
    assert S.isprime(p)
    T,cs,rows,lens=integer_matrix(n,k)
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
    product_check(lead,rows[m//3:],k,p)



if __name__=="__main__":
    levels=(-1,1,3,5,7,9)
    for k in ([int(sys.argv[1])] if len(sys.argv)>1 else levels):
        assert k in levels
        print("36f =",k,flush=True)
        start=time()
        certificate(k)
