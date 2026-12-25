"""Reference solver for binary rational ellipses with arbitrary rational halfplanes.
Return (native point or None, mathematical branch). All comparisons are exact.
The only lattice reduction uses one prescribed Farey cap. This implementation
materializes integers and supplies a reference for the addressed proof.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, lcm
from threading import Lock

# A polynomial is the tuple of its nonzero (radical-monomial mask, rational
# coefficient) entries. Each positive square root is recorded over earlier roots.
_RAD = []
_RAD_INDEX = {}
_SOLVE_LOCK = Lock()


def _poly(d):
    return tuple(sorted((m,v) for m,v in d.items() if v))


def _const(v):
    return ((0,F(v)),) if v else ()


def _add(a,b):
    d = dict(a)
    for m,v in b:
        d[m] = d.get(m,0)+v
    return _poly(d)


def _neg(a):
    return tuple((m,-v) for m,v in a)


@lru_cache(8192)
def _mono(a,b):
    repeat = a & b
    if not repeat:
        return ((a | b,F(1)),)
    j = repeat.bit_length()-1
    mask = 1 << j
    return _mul(_mono(a^mask,b^mask),_RAD[j])


@lru_cache(8192)
def _mul(a,b):
    d = {}
    for m,u in a:
        for n,v in b:
            for h,w in _mono(m,n):
                d[h] = d.get(h,0)+u*v*w
    return _poly(d)


@lru_cache(16384)
def _sign(a):
    if not a:
        return 0
    j = a[-1][0].bit_length()-1
    if j < 0:
        return 1 if a[0][1]>0 else -1
    mask = 1 << j
    lo = tuple((m,v) for m,v in a if m < mask)
    hi = tuple((m^mask,v) for m,v in a if m >= mask)
    s,t = _sign(lo),_sign(hi)
    if not s:
        return t
    if not t or s == t:
        return s
    diff = _add(_mul(lo,lo),_neg(_mul(_mul(hi,hi),_RAD[j])))
    return s*_sign(diff)


class Real:
    __slots__ = ('n','d')

    def __init__(self, n, d=None):
        if isinstance(n,Real):
            self.n,self.d = n.n,n.d
            return
        if d is None:
            n,d = _const(n),_const(1)
        if not n:
            d = _const(1)
        if len(d) == 1 and d[0][0] == 0:
            scale = d[0][1]
            n,d = tuple((m,v/scale) for m,v in n),_const(1)
        self.n,self.d = n,d

    def __add__(self,other):
        b = Real(other)
        if self.d == b.d:
            return Real(_add(self.n,b.n),self.d)
        return Real(_add(_mul(self.n,b.d),_mul(b.n,self.d)),_mul(self.d,b.d))

    __radd__ = __add__

    def __neg__(self):
        return Real(_neg(self.n),self.d)

    def __sub__(self,other):
        return self+(-Real(other))

    def __rsub__(self,other):
        return Real(other)+(-self)

    def __mul__(self,other):
        b = Real(other)
        return Real(_mul(self.n,b.n),_mul(self.d,b.d))

    __rmul__ = __mul__

    def __truediv__(self,other):
        b = Real(other)
        if not b.sign():
            raise ZeroDivisionError()
        return Real(_mul(self.n,b.d),_mul(self.d,b.n))

    def __rtruediv__(self,other):
        return Real(other)/self

    def sign(self):
        return _sign(self.n)*_sign(self.d)

    def __lt__(self,other):
        return (self-other).sign() < 0

    def __le__(self,other):
        return (self-other).sign() <= 0

    def absolute(self):
        return -self if self.sign()<0 else self

    def sqrt(self):
        s = self.sign()
        if s < 0:
            raise ValueError('negative root')
        if not s:
            return Real(0)
        rad = _mul(self.n,self.d)
        if len(rad) == 1 and rad[0][0] == 0:
            x = rad[0][1]
            n,d = isqrt(x.numerator),isqrt(x.denominator)
            if n*n == x.numerator and d*d == x.denominator:
                return Real(_const(F(n,d)),self.d if _sign(self.d)>0 else _neg(self.d))
        j = _RAD_INDEX.get(rad)
        if j is None:
            j = len(_RAD)
            _RAD_INDEX[rad] = j
            _RAD.append(rad)
        return Real(((1<<j,F(1)),),self.d if _sign(self.d)>0 else _neg(self.d))

    def floor(self):
        if len(self.n)<=1 and (not self.n or self.n[0][0]==0) and self.d==_const(1):
            return self.n[0][1]//1 if self.n else 0
        size=1
        while self < -size or not self < size:
            size*=2
        lo,hi=-size,size
        while hi-lo>1:
            mid=(hi+lo)//2
            if self < mid:
                hi=mid
            else:
                lo=mid
        return lo


def _dot(p,q):
    return p[0]*q[0]+p[1]*q[1]


def _cross(p,q):
    return p[0]*q[1]-p[1]*q[0]


def _addv(p,q):
    return p[0]+q[0],p[1]+q[1]


def _subv(p,q):
    return p[0]-q[0],p[1]-q[1]


def _mulv(c,p):
    return p[0]*c,p[1]*c


def _rot(p):
    return -p[1],p[0]


def _expand(u,v,p):
    return _addv(_mulv(p[0],u),_mulv(p[1],v))


def _round(x):
    return (Real(x)+F(1,2)).floor()


def _bez(a,b):
    p,q,r,s=1,0,0,1
    while b:
        k=a//b
        a,b=b,a-k*b
        p,r=r,p-k*r
        q,s=s,q-k*s
    return (p,q) if a==1 else (-p,-q)


def _farey(a,m,n):
    # Stern-Brocot partial quotients, batched exactly on explicit words.
    x=a//m
    a-=x*m
    p,q,r,t=0,1,1,1
    while q+t<=n:
        e=a*q-m*p
        f=m*r-a*t
        if e>f:
            k=min((e-1)//f,(n-q)//t)
            p,q=p+k*r,q+k*t
        else:
            k=min((f-1)//e,(n-t)//q)
            r,t=r+k*p,t+k*q
    return (p+x*q,q),(r+x*t,t)


def _reduced(rows):
    u,v=rows
    aa=_dot(u,u)
    d=_cross(u,v).absolute()/aa
    sigma=-_dot(u,v)/aa
    if d < 1:
        n=1
        while 4*n*n*d<=1:
            n*=2
        den=1
        while den<=n or den*d<4:
            den*=2
        num=2*((sigma*den/2).floor())+1
        z,w=_farey(num,den,n)
        def approx(z):
            p,q=z
            return (F(p)-F(num,den)*q)**2+d*d*q*q
        if approx(w)<approx(z):
            z,w=w,z
    else:
        z,w=(1,0),(0,1)
    uz,vw=_expand(u,v,z),_expand(u,v,w)
    k=_round(_dot(uz,vw)/_dot(uz,uz))
    w=_subv(w,_mulv(k,z))
    vw=_subv(vw,_mulv(k,uz))
    c=_dot(uz,vw)/_dot(uz,uz)
    best=(1,0)
    bestval=_dot(uz,uz)
    if d<1:
        for j in range(1,27): # allow sign reversal of any shortest vector
            i=_round(-j*c)
            h=_expand(uz,vw,(i,j))
            val=_dot(h,h)
            if val<bestval:
                best,bestval=(i,j),val
    i,j=best
    l,b=_bez(i,j)
    first,second=_expand(z,w,best),_expand(z,w,(-b,l))
    f,g=_expand(u,v,first),_expand(u,v,second)
    shift=_round(_dot(f,g)/_dot(f,f))
    return first,_subv(second,_mulv(shift,first)),bestval


def _native_coeff(row):
    if any(type(x) not in (int,F) for x in row):
        raise ValueError('exact rationals required')
    scale=lcm(*(F(x).denominator for x in row))
    return tuple(int(x*scale) for x in row)


def _eval(form,p):
    a,b,c,d,e,f=form
    x,y=p
    return a*x*x+b*x*y+c*y*y+d*x+e*y+f


def _clip(form,walls,n,h,k):
    p=_mulv(k,h)
    t=_rot(n)
    a,b,c,d,e,f=form
    x,y=p
    i,j=t
    A=a*i*i+b*i*j+c*j*j
    B=(2*a*x+b*y+d)*i+(b*x+2*c*y+e)*j
    C=_eval(form,p)
    disc=B*B-4*A*C
    if disc<0:
        return None
    root=isqrt(disc)
    low=-((B+root)//(2*A))
    high=(-B+root)//(2*A)
    for i,j,rhs in walls:
        v=i*t[0]+j*t[1]
        w=rhs-i*x-j*y
        if v>0:
            high=min(high,w//v)
        elif v<0:
            low=max(low,-((-w)//v))
        elif w<0:
            return None
    return _addv(p,_mulv(low,t)) if low<=high else None


def _line_candidates(form,walls):
    a,b,c,_,_,_=form
    points=[]
    for j,(u,v,h) in enumerate(walls):
        for g,k,r in walls[:j]:
            dd=u*k-g*v
            if dd:
                points.append((Real(F(h*k-r*v,dd)),Real(F(u*r-g*h,dd))))
        base=(Real(F(h,u)),Real(0)) if u else (Real(0),Real(F(h,v)))
        direction=(-v,u)
        # Solve Q(base+t*direction)=0 in the single line parameter.
        A=a*v*v-b*u*v+c*u*u
        B=(2*a*base[0]+b*base[1]+form[3])*(-v)+(b*base[0]+2*c*base[1]+form[4])*u
        disc=B*B-4*A*_eval(form,base)
        if disc.sign()>=0:
            root=disc.sqrt()
            for sign in (-1,1):
                points.append(_addv(base,_mulv((-B+sign*root)/(2*A),direction)))
    return points


def _supports(form,walls,center,radius,det,static,n,known=None):
    a,b,c,_,_,_=form
    # (inverse Gram)*n, for Gram [[a,b/2],[b/2,c]].
    g=( (4*c*n[0]-2*b*n[1])/det,(-2*b*n[0]+4*a*n[1])/det )
    factor=(radius/_dot(n,g)).sqrt()
    tangent=[_addv(center,_mulv(factor,g)),_subv(center,_mulv(factor,g))]
    pool=list(known or [])+[p for p in static+tangent if _eval(form,p)<=0
                                and all(u*p[0]+v*p[1]<=h for u,v,h in walls)]
    if not pool:
        return None
    return min(pool,key=lambda p:_dot(n,p)),max(pool,key=lambda p:_dot(n,p))


def solve(ellipse,walls=(),strict=False):
    """Walls (u,v,h) mean ux+vy<=h; fourth True selects strict inequality."""
    # Radical generators and their memoized monomials are local to one problem.
    # Release their coefficients on every exit, including rejection of bad input.
    with _SOLVE_LOCK:
        try:
            return _solve(ellipse,walls,strict)
        finally:
            _RAD.clear()
            _RAD_INDEX.clear()
            _mono.cache_clear()
            _mul.cache_clear()
            _sign.cache_clear()


def _solve(ellipse,walls,strict):
    if len(ellipse)!=6 or type(strict) is not bool:
        raise ValueError('six rational ellipse coefficients and a strictness flag required')
    a,b,c,d,e,f=_native_coeff(ellipse)
    if a<=0 or (det:=4*a*c-b*b)<=0:
        raise ValueError('positive definite quadratic part required')
    form=a,b,c,d,e,f+int(strict)
    guards=[]
    for row in walls:
        if len(row) not in (3,4) or (len(row)==4 and type(row[3]) is not bool):
            raise ValueError('invalid wall')
        u,v,h=_native_coeff(row[:3])
        h-=int(len(row)==4 and row[3])
        if u or v:
            guards.append((u,v,h))
        elif h<0:
            return None,'empty-wall'
    center=(Real(F(b*e-2*c*d,det)),Real(F(b*d-2*a*e,det)))
    radius=-_eval(form,center)
    def valid(point):
        return _eval(form,point)<=0 and all(u*point[0]+v*point[1]<=h for u,v,h in guards)
    def point(p):
        z=(p[0].floor(),p[1].floor())
        return z if valid(z) else None
    if radius.sign()<0:
        return None,'empty-ellipse'
    if radius.sign()==0:
        return point(center),'point-ellipse'
    static=_line_candidates(form,guards)
    xpair=_supports(form,guards,center,radius,det,static,(Real(1),Real(0)))
    if xpair is None:
        return None,'empty-real'
    A,B=xpair
    if (B[0]-A[0]).sign()==0:
        k=A[0].floor()
        if (A[0]-k).sign():
            return None,'vertical'
        return _clip(form,guards,(1,0),(1,0),k),'vertical'
    ab=_subv(B,A)
    normal=_rot(ab)
    near,far=_supports(form,guards,center,radius,det,static,normal,known=[A,B])
    E=max((near,far),key=lambda p:_cross(ab,_subv(p,A)).absolute())
    ac=_subv(E,A)
    determinant=_cross(ab,ac)
    if determinant.sign()==0:
        for u,v,r in guards:
            if (u*A[0]+v*A[1]-r).sign()==0 and (u*B[0]+v*B[1]-r).sign()==0:
                g=gcd(u,v)
                if r%g:
                    return None,'wall-line'
                n=(u//g,v//g)
                return _clip(form,guards,n,_bez(*n),r//g),'wall-line'
        raise ArithmeticError('a nontrivial flat intersection needs an active line')
    rows=((ab[0],ac[0]),(ab[1],ac[1]))
    z,w,shortest_sq=_reduced(rows)
    if Real(25)<shortest_sq:
        # T^-1 J = J T^t / det(T) sends dual reduced basis to a primal one.
        u,v=_rot(z),_rot(w)
        target=_addv(A,_mulv(F(1,3),_addv(ab,ac)))
        def chart(p):
            return (_cross(p,ac)/determinant,_cross(ab,p)/determinant)
        U,V=chart(u),chart(v)
        S=chart(target)
        j=_round(_cross(U,S)/_cross(U,V))
        i=_round(_dot(U,_subv(S,_mulv(j,V)))/_dot(U,U))
        witness=_expand(u,v,(i,j))
        if not valid(witness):
            raise ArithmeticError('covering-radius reconstruction failed')
        return witness,'thick'
    if _cross(z,w) < 0:
        w=_mulv(-1,w)
    section=(w[1],-w[0])
    t0=_dot(z,A)
    z1,z2=_dot(z,ab),_dot(z,ac)
    left=t0+min(-z1,2*z1)-z2.absolute()
    right=t0+max(-z1,2*z1)+z2.absolute()
    lo=-(-left).floor()
    hi=right.floor()
    if hi-lo>25:
        raise ArithmeticError('thin width bound failed')
    for k in range(lo,hi+1):
        witness=_clip(form,guards,z,section,k)
        if witness is not None:
            return witness,'wall-slice' if guards else 'ellipse-slice'
    return None,'thin-empty'


def _squares(terms,radius):
    a=b=c=d=e=0
    f=-radius
    for scale,(u,v,k) in terms:
        a+=scale*u*u
        b+=2*scale*u*v
        c+=scale*v*v
        d+=2*scale*k*u
        e+=2*scale*k*v
        f+=scale*k*k
    return a,b,c,d,e,f


def whole_fixtures():
    """Check each native witness and independently derive YES/NO expectations."""
    thin=_squares([(16,(13,-8,-F(20351,2))),(F(1,1000**2),(8,13,70321))],1)
    thick=_squares([(1,(1,0,-101)),(1,(0,1,-907))],100)
    circle=(1,0,1,0,0,-25)
    cases=[
        # First squared linear reading has magnitude at least four on the grid.
        ('thin translated diagonal',thin,[],False,False,'thin-empty'),
        ('thick translated disk',thick,[],False,True,'thick'),
        ('shared wall cap',circle,[(-1,0,-3),(0,1,2)],False,True,'wall-slice'),
        ('closed tangent',circle,[(-1,0,-5)],False,True,'vertical'),
        ('open tangent',circle,[(-1,0,-5)],True,False,'empty-real'),
        ('vertical noninteger',circle,[(2,0,1),(-2,0,-1)],False,False,'vertical'),
        ('tilted integer line',circle,[(2,2,4),(-1,-1,-2)],False,True,'wall-line'),
        ('tilted fractional line',circle,[(2,2,5),(-2,-2,-5)],False,False,'wall-line'),
        ('native singleton',(4,0,4,-24,8,40),[],False,True,'point-ellipse'),
        ('strict halfplane',circle,[(-1,0,-5,True)],False,False,'empty-real'),
        ('rational coefficients',tuple(F(k,11) for k in circle),[(F(-1,7),0,F(-3,7))],True,True,'wall-slice'),
    ]
    traces = {}
    for name,form,walls,strict,expected,expected_kind in cases:
        z,kind=solve(form,walls,strict)
        if (z is not None)!=expected or kind!=expected_kind:
            raise ValueError((name,z,kind,expected,expected_kind))
        if z is not None:
            val=_eval(form,z)
            if val>0 or (strict and val==0):
                raise ValueError((name,'invalid native quadratic score'))
            for row in walls:
                x,y,h=row[:3]
                score=x*z[0]+y*z[1]-h
                if score>0 or (len(row)==4 and row[3] and score==0):
                    raise ValueError((name,'invalid native wall'))
        traces[name]={'point':list(z) if z is not None else None,'branch':kind}
    return traces



def whole_crosscheck(count=200):
    """Independent bounded exhaustive comparison for a reproducible small family."""
    import random
    rng = random.Random(280012)
    for trial in range(count):
        a,c = rng.randrange(1,6),rng.randrange(1,6)
        limit = isqrt(4*a*c-1)
        b = rng.randint(-limit,limit)
        x,y = rng.randint(-4,4),rng.randint(-4,4)
        radius = rng.randint(0,32)
        form = (a,b,c,-2*a*x-b*y,-b*x-2*c*y,a*x*x+b*x*y+c*y*y-radius)
        walls = []
        for _ in range(rng.randint(0,4)):
            g,h,r = (rng.randint(-4,4) for _ in range(3))
            walls.append((g,h,r,rng.choice((True,False))))
        strict = rng.choice((True,False))
        witness,branch = solve(form,walls,strict)
        # det(G)/trace(G) >= 1/40 in this family, and each center coordinate
        # is at most four in absolute value. This brute force is test-only.
        bound = 5 + isqrt(40*radius)
        def feasible(p):
            return (_eval(form,p) + int(strict) <= 0
                    and all(u*p[0]+v*p[1]<=r-int(s) for u,v,r,s in walls))
        direct = any(feasible((i,j)) for i in range(-bound,bound+1)
                     for j in range(-bound,bound+1))
        if direct != (witness is not None) or (witness is not None and not feasible(witness)):
            raise ValueError((trial,form,walls,strict,branch,witness,direct))
    return count


def _load_instance(raw):
    def rational(x):
        if type(x) is int:
            return x
        if isinstance(x,list) and len(x)==2 and all(type(k) is int for k in x):
            return F(*x)
        raise ValueError('expected an integer or [numerator,denominator]')
    form=[rational(x) for x in raw['ellipse']]
    walls=[tuple(rational(x) for x in row[:3])+tuple(row[3:]) for row in raw.get('walls',[])]
    return solve(form,walls,raw.get('strict',False))


if __name__ == '__main__':
    import argparse
    import json
    from pathlib import Path
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--instance',type=Path)
    args.add_argument('--cross-check',action='store_true')
    opt=args.parse_args()
    if opt.instance:
        z,branch=_load_instance(json.loads(opt.instance.read_text()))
        result={'point':z,'branch':branch}
    elif opt.cross_check:
        result={'independent_box_comparisons':whole_crosscheck()}
    else:
        result=whole_fixtures()
    print(json.dumps(result,sort_keys=True,separators=(',',':')))
