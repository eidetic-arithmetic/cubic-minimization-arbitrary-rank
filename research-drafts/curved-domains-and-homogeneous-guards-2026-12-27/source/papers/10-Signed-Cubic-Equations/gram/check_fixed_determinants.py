"""Independent checks of the exact lift on negative levels and the cleared identity."""
from random import Random
R = Random(577)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

def norm(x):
    return dot(x,x)

def num():
    return R.randint(-9,9)

def evaluate(y,X,b,t,A,B,u,v,z,w,zp,wp,Z,hats,n,h1,P,g,K):
    W = [y,h1,A,B,u,v,z,w,zp,wp] + hats
    Xr,br = Z
    reports = [zp-g*Xr[6], wp-g*Xr[7], -B+2*g*Xr[5]-br[2]-z-g*Xr[8],
               A-2*g*Xr[4]-br[3]-w-g*Xr[9],
               A-g*Xr[4]-4*P*3*(2*h1+y), h1-n*y]
    J = y*(u*u+v*v+A*w-B*z)+u*(y*wp-g*X*w)-v*(y*zp-g*X*z)
    assert (J-y**3)%P == 0
    F = y**3+(J-y**3)//P+K*(t*norm(W)-2*X*dot(Xr,W)-2*b*dot(br,W)+
                              y*(norm(Xr)+norm(br)+norm(reports)))
    slack=y*t-X**2-b**2
    res=[y*s-x*a for x,row in zip([X,b],Z) for s,a in zip(row,W,strict=True)]
    assert y*F==y**4+y*((J-y**3)//P)+K*(slack*norm(W)+norm(res)+y*y*norm(reports))
    return F

P=5
g=4*P
K=2+(2*(2+3*g))**2
for _ in range(1600):
    y,X,b,t,z,w,n,h1=(num() for i in range(8))
    hats=[num() for i in range(6)]
    A,B,u,v,zp,wp=[P*a for a in hats]
    Z=[[num() for i in range(16)] for j in range(2)]
    evaluate(y,X,b,t,A,B,u+y,v,z,w,zp,wp,Z,hats,n,h1,P,g,K)
print("Cleared determinant identities: 1600")
for h in range(-50,1):
    for n in range(17):
        def value(q,add):
            Z=[[0]*16 for j in range(2)]
            for a,(i,j) in zip(add,[(0,2),(0,3),(1,6),(1,7)],strict=True):
                Z[i][j]=a
            return evaluate(1,0,0,h,P,0,1,0,0,q,0,0,Z,[1,0,0,0,0,0],n,n,P,g,K)
        C=value(0,[0]*4)-1
        q=R.randrange(3*K)
        add=[num() for i in range(4)]
        assert value(q,add)==1+q+C+K*((h+1)*q*q-2*P*q+norm(add))
        if h<0:
            assert value(q+K,add)<value(q,add)
print("Negative lines and axis: 867")
