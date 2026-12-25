"""Exact reference for accelerated Farey navigation. All numeric tests use integers."""

I=(1,0,0,1)


def mat(a,b):
    p,h,q,k=a
    r,s,t,u=b
    return (p*r+h*t,p*s+h*u,q*r+k*t,q*s+k*u)


def power(a,k):
    z=I
    while k:
        if k&1:
            z=mat(z,a)
        k//=2
        if k:
            a=mat(a,a)
    return z


def sign(x):
    # h+k*alpha has the sign of h^3+2*k^3 even for opposite signs.
    h,k=x
    n=h**3+2*k**3
    return (n>0)-(n<0)


def sub(x,y,b=1):
    return (x[0]-b*y[0],x[1]-b*y[1])


def tail(c,carrier):
    p,h,q,k=c
    e=p*k-h*q
    if abs(e)!=1:
        raise ValueError("prefix determinant")
    a,b,d,f=mat((e*k,-e*h,-e*q,e*p),carrier)
    return (b,a),(f,d)


def accelerated(N,carrier=I):
    """Farey neighbours of carrier(cuberoot(2)) at order N, assuming slope in (1,2)."""
    if N<1:
        raise ValueError("positive order required")
    c=I
    groups=[]
    while True:
        u,v=tail(c,carrier)
        if sign(v)<=0 or sign(sub(u,v))<=0:
            raise ValueError("invalid complete quotient")
        lower,upper=1,2
        while sign(sub(u,v,upper))>=0:
            upper*=2
        while upper-lower>1:
            mid=(lower+upper)//2
            if sign(sub(u,v,mid))>0:
                lower=mid
            else:
                upper=mid
        E=(lower,1,1,0)
        lo,hi=0,2*N.bit_length()+5
        while hi-lo>1:
            j=(lo+hi)//2
            C=mat(c,power(E,j))
            a,b=tail(C,carrier)
            if C[2]<=N and sign(b)>0 and sign(sub(a,b))>0:
                lo=j
            else:
                hi=j
        if not lo:
            break
        groups.append([lower,lo])
        c=mat(c,power(E,lo))
    p,h,q,k=c
    s=(N-k)//q
    left=(p,q)
    right=(h+s*p,k+s*q)
    if left[0]*right[1]>right[0]*left[1]:
        left,right=right,left
    if (right[0]*left[1]-left[0]*right[1]!=1 or left[1]+right[1]<=N
            or min(left[1],right[1])<=0 or max(left[1],right[1])>N):
        raise ValueError("invalid terminal bracket")
    a,b=tail((right[0],left[0],right[1],left[1]),carrier)
    if min(sign(a),sign(b))<=0:
        raise ValueError("terminal bracket misses slope")
    return [list(left),list(right)],groups


def navigation_tests():
    from math import gcd
    brackets=[]
    left=(1,1); right=(2,1)
    for n in range(1,257):
        # Independent enumeration, adding the fractions with denominator n.
        lo,hi=n,2*n
        while hi-lo>1:
            mid=(lo+hi)//2
            if mid**3<2*n**3:
                lo=mid
            else:
                hi=mid
        if lo*left[1]>left[0]*n:
            g=gcd(lo,n);left=lo//g,n//g
        if hi*right[1]<right[0]*n:
            g=gcd(hi,n);right=hi//g,n//g
        pair,groups=accelerated(n)
        if pair!=[list(left),list(right)]:
            raise ValueError("exhaustive neighbour mismatch")
        if n in (3,4,25,100,256):
            brackets.append(dict(N=n,pair=pair,runs=groups))
    # A separate, varying-slope stress case: exactly 2048 leading unit digits.
    carrier=power((1,1,1,0),2048)
    # carrier(alpha) has another 1 after the prefix; cutoff at its 2048th digit.
    N=carrier[2]
    pair,groups=accelerated(N,carrier)
    if groups!=[[1,2048]] or [carrier[0],carrier[2]] not in pair:
        raise ValueError("long block failed")
    return dict(exhaustive_orders=256,brackets=brackets,
                synthetic_run=2048,synthetic_denominator_bits=N.bit_length())


def boundary_tests():
    """Test all signs of the parameter and the strict denominator cutoff."""
    from fractions import Fraction
    from algebra import Field
    from residual import score

    K = Field([-2, 0, 0, 1], [1, 2])
    records = []
    for value in (-2, -1, Fraction(-3, 4), Fraction(-1, 3), 0,
                  Fraction(1, 3), Fraction(3, 4), Fraction(99, 100), 1, 2):
        b = abs(Fraction(value))
        if 0 < b < 1:
            order = (b.denominator - 1) // b.numerator
            pair, _ = accelerated(order)
            signs = [score(K, [0, 1], [b], p, q) for p, q in pair]
            # Include the forbidden reciprocal boundary in the independent scan.
            brute = [score(K, [0, 1], [b], p, q) for q in range(1, order + 2)
                     for p in range(0, 2*q + 2)]
            if any((min(signs) < j) != (min(brute) < j) for j in (0, 1)):
                raise ValueError("strict or weak boundary")
            decision = [min(signs) < 0, min(signs) <= 0]
        else:
            order, decision = 0, [False, False]
        records.append([str(value), order, decision])
    return records


if __name__=="__main__":
    print(navigation_tests())
