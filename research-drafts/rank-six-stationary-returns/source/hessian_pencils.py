"""Exact regressions for two-dimensional pencils of sparse Hessian matrices."""
from fractions import Fraction as F
from math import ceil, floor, gcd, isqrt


def _require(test, label):
    if not test:
        raise ValueError(label)


def _sign_rad(h, k):
    # h+k*cuberoot(2) and h^3+2*k^3 have the same sign.
    x = h**3+2*k**3
    return (x > 0)-(x < 0)


def _pell_rows(qmax):
    p, q = 1, 0
    r, t = 1, 1
    while t <= qmax:
        yield r, t
        p, q, r, t = r,t,2*r+p,2*t+q


def _periodic_axes(mats):
    """Rational projective zeros of all two-image determinants, or None for all."""
    quadrics = []
    for pos,(a,b,c) in enumerate(mats):
        for h,j,k in mats[:pos]:
            f = (a*j-b*h,a*k-c*h,b*k-c*j)
            if any(f):
                quadrics.append(f)
    if not quadrics:
        return None
    a,b,c = quadrics[0]
    pts = set()
    if c == 0:
        pts.add((0,1))
        if b:
            m = F(-a,b)
            pts.add((m.denominator,m.numerator))
    else:
        disc = b*b-4*a*c
        if disc >= 0 and isqrt(disc)**2 == disc:
            for sg in (1,-1):
                m = F(-b+sg*isqrt(disc),2*c)
                pts.add((m.denominator,m.numerator))
    return sorted(v for v in pts
                  if all(a*v[0]**2+b*v[0]*v[1]+c*v[1]**2 == 0 for a,b,c in quadrics))


def pencil_tests():
    split = _periodic_axes([(4,2,1),(1,-2,4)])
    _require(split == [(1,-2),(2,1)], "periodic axes of shared-index five")
    _require(_periodic_axes([(2,0,1),(0,1,0)]) == [], "irrational pencil end")
    _require(_periodic_axes([(1,0,1),(0,-1,0),(0,0,1)]) == [], "full-span seam")
    _require(_periodic_axes([(2,1,3),(6,3,9)]) is None, "all periodic directions")

    # Genuine rank-two sparse matrix A=[[2,-s],[-s,1]], s=P/Q-alpha/Q^3.
    # The chosen lower Pell convergents obey P^2-2 Q^2=-1.
    # Since 1<alpha<2, 0<s<sqrt(2) and sqrt(det A)<2/Q for Q>=3.
    # Centered clipping |x-x0|<=X with X<=Q*H/3 thus gives W=2X, max h=H.
    rows = []
    answers = {False:0,True:0}
    branches = {"thin":0,"thick":0}
    for p,q in _pell_rows(6000):
        if q<3 or p*p-2*q*q != -1:
            continue
        s0 = F(p,q)
        s1 = F(-1,q**3)
        for t in (4,8,16,32,64):
            height = F(1,t)
            X = floor(q*height/3)
            if X<=4:
                continue
            W=2*X
            order=isqrt(W*t)
            curr=(1,0)
            prev=(1,0)
            for point in _pell_rows(order):
                curr,prev = point,curr
            basis=[(-curr[0],curr[1]),(-prev[0],prev[1])]
            (a,b),(c,d)=basis
            det=a*d-b*c
            _require(abs(det)==1,"quadratic convergent pair")
            # R need not be rational. Use its floor to obtain a conservative
            # integer-only test of |p_i+s*q_i|<=10/R.
            for z,r in basis:
                _require(_sign_rad((z+s0*r)*(order+1)-12,s1*r*(order+1))<=0,
                         "positive basis error")
                _require(_sign_rad(-(z+s0*r)*(order+1)-12,-s1*r*(order+1))<=0,
                         "negative basis error")
                _require(r<=order,"basis denominator")
            short=None
            for r in range(1,8*t+1):
                center=floor(-s0*r)
                for z in range(center-1,center+3):
                    if (_sign_rad(W*(z+s0*r)-8,W*s1*r)<=0
                        and _sign_rad(-W*(z+s0*r)-8,-W*s1*r)<=0):
                        i=(d*z-c*r)//det
                        j=(-b*z+a*r)//det
                        _require((i*a+j*c,i*b+j*d)==(z,r),"basis inverse")
                        if 12**2*W*height>8**2:
                            _require(max(abs(i),abs(j))<=2*12**2,"coefficient enumeration")
                        if short is None and gcd(i,j)==1:
                            short=(z,r)
            branch="thin" if short else "thick"
            branches[branch]+=1
            for x0,y0 in ((F(0),F(0)),(F(1,2),F(1,2)),(F(1,3),F(5,7))):
                for strict in (True,False):
                    direct=False
                    sliced=False
                    for x in range(ceil(x0-X),floor(x0+X)+1):
                        X0=x-x0
                        yapprox=floor(s0*X0+y0)
                        for y in (yapprox-1,yapprox,yapprox+1,yapprox+2):
                            Y0=y-y0
                            sg=_sign_rad(2*X0**2-2*s0*X0*Y0+Y0**2-height**2,-2*s1*X0*Y0)
                            if sg<0 or (sg==0 and not strict):
                                direct=True
                                if short:
                                    z,r=short
                                    # D uses the leftmost center (x0-X,y0-sX);
                                    # calculate the algebraic bound directly.
                                    k=z*x+r*y
                                    D0=z*(x0-X)+r*(y0-s0*X)
                                    D1=-r*s1*X
                                    _require(_sign_rad(k-D0-16,-D1)<=0
                                             and _sign_rad(D0-k-16,D1)<=0,
                                             "integer line index outside cap")
                                    sliced=True
                    _require((sliced if short else True)==direct,"thick/thin comparison")
                    answers[direct]+=1
            rows.append([q,t,order,branch])
    _require(all(answers.values()) and all(branches.values()),"missing pencil outcomes")
    return {"rational_axes":[list(z) for z in split],"quadratic_end_tests":rows,
            "no":answers[False],"yes":answers[True],"by_branch":branches}


if __name__=="__main__":
    print(pencil_tests())
