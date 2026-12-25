from fractions import Fraction as Q


def septic_cover_fixture():
    """Exact identities on y²=x(x⁴+x³+4), with the transitive degree-seven puncture."""
    from exact import check, poly, var
    x = var(0)
    quartic = x**4+x**3+4
    f = x*quartic
    h = x**7-4
    k = x**2+Q(1,2)*x**6
    # h divides the reduced numerator of t times its conjugate, so the
    # apparent poles over h=0 occur on just one sheet (k nonzero there).
    reduction = poly(0)
    for mon,c in (k*k-f).items():
        n = len(mon)
        reduction += c*4**(n//7)*x**(n%7)
    check(not reduction,"septic conjugate sheet")
    # k=x²(1+x⁴/2) is nonzero at h=0, by irreducibility of x^7-4
    # (x=theta² generates Q(theta), theta^7=2).
    r_aff = (1+x**5)*k - Q(1,2)*x**4*h
    check(r_aff == x**2+2*x**4+Q(1,2)*x**6+x**7,"r numerator")
    check(quartic.at([0])==4 and quartic.at([Q(-3,4)])==Q(997,256),
          "quartic positivity and smoothness")
    # ord_infty x=-2, ord_infty y=-5. No ties between odd and even pole order.
    t_order = min(-5,-2*max(map(len,k)))-(-2*7)
    r_order = min(-5-2*5,-2*max(map(len,r_aff)))-(-2*8)
    check((t_order,r_order)==(2,1),"infinity valuation")
    # u=theta. Check leading residue of h²U at the closed puncture.
    u=var(0)
    def mod_seven(p):
        return sum((c*2**(len(m)//7)*u**(len(m)%7) for m,c in p.items()),poly(0))
    coord = u**2
    kval = mod_seven(k.subst([coord]))
    check(kval==u**5+u**4 and not mod_seven(h.subst([coord])) and
          not mod_seven(kval*kval-f.subst([coord])),"marked point")
    leading = mod_seven(4*coord*kval*kval)
    root = mod_seven(2*u*kval)
    check(bool(leading) and leading==mod_seven(root*root),"split boundary")
    # A=(a+b y)/h³ and B=(c+d y)/h³ in the once-punctured coordinate ring.
    vectors = [['256', '-568', '56', '-132', '368/3', '1823/3', '-972', '544/3', '-952/3', '3107/6', '-2120/3', '-343', '-4403/12', '55', '491/3', '-1819/3', '925/24', '955/12', '-152/3', '-293/6', '13/3', '0'], ['-40/3', '384', '-88', '629/3', '-1720/3', '332/3', '-20', '-46/3', '-770/3', '-343', '677/4', '-130', '356/3', '-937/3', '64', '159/2', '-332/3', '2/3', '-4'], ['-256', '0', '-256', '440', '8', '-124', '-176', '1825/3', '36', '-196', '76', '271/2', '2', '-97', '185/4', '3', '0', '-12', '97/8', '-1/12', '2', '1'], ['0', '128', '40/3', '-128', '88', '139/3', '16/3', '-196', '176', '18', '0', '-49', '283/4', '0', '0', '0', '0', '0', '-2']]
    a,b,c,d=[sum((Q(z)*x**i for i,z in enumerate(row)),poly(0)) for row in vectors]
    def times(first,second):
        a,b=first; c,d=second
        return a*c+f*b*d, a*d+b*c
    for pair in ((a,b),(c,d)):
        A0,A1=pair
        for order in range(3):
            value=A0-k*A1
            rem=sum((z*4**(len(m)//7)*x**(len(m)%7) for m,z in value.items()),poly(0))
            check(not rem,"regularity at hyperelliptic conjugates")
            A0,A1=2*f*A1.derivative(0)+f.derivative(0)*A1,2*A0.derivative(0)
    UU=times((k,poly(1)),(k,poly(1))); VV=times((r_aff,1+x**5),(r_aff,1+x**5))
    AU=times((a,b),tuple(x*x*w for w in UU)); BV=times((c,d),VV)
    check(AU[0]+BV[0]==x*h**5 and not (AU[1]+BV[1]),"unit Bezout identity")
    check(k*k-f==x*h*(1+Q(1,4)*x**4),"finite zero fiber")
    check(a.get((0,)*21,0)==0 and c.get((0,)*21,0)==1,"old infinity Bezout readings")
    from math import gcd,isqrt
    def divisors(n):
        return sorted({d for k0 in range(1,isqrt(n)+1) if n%k0==0
                       for d in (k0,n//k0)})
    roots=[]
    for j in range(-21,22):
        if j==0:
            continue
        coeff=[2-2*j*j,0,0,-2*j,-2*j,0,0,j*j]
        i=next(i for i,v in enumerate(coeff) if v)
        if i:
            roots.append([j,"0"])
        coeff=coeff[i:]
        for u0 in divisors(abs(coeff[0])):
            for q0 in divisors(coeff[-1]):
                if gcd(u0,q0)!=1:
                    continue
                for pp in (-u0,u0):
                    d=len(coeff)-1
                    value=sum(v*pp**i*q0**(d-i) for i,v in enumerate(coeff))
                    if value==0:
                        roots.append([j,str(Q(pp,q0))])
    check(roots==[[-1,"0"],[1,"0"]],"complete Runge value search")
    return {"genus":2,"rational_roots":roots,"complete_native_points":[[0,0,1,0,0,1]],"boundary_degree":7,"upstairs_degrees":[7,7],
            "W0_second_reading":"1/4","old_infinity_second_reading":"1",
            "orders_at_old_infinity":[t_order,r_order],
            "bezout_numerator_coefficients":vectors,"leading_residue":leading.data(),"leading_residue_root":root.data()}
