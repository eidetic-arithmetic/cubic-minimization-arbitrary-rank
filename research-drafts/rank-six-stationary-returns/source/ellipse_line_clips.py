"""Exact integral line clips for a rational positive-definite ellipse and walls.

The ellipse is a six-tuple giving ax²+bxy+cy²+dx+ey+f <= 0.
Each wall is (u,v,w) for ux+vy <= w. Data may be int/Fraction.
A primitive row n and a section h satisfy n.h=1. The returned inclusive
parameter interval lists every lattice point on n.z=k through z=k*h+t*(-n_y,n_x).
"""
from fractions import Fraction
from math import isqrt, lcm


def _integer_coefficients(values, arity):
    values = tuple(values)
    if len(values) != arity or any(type(v) not in (int, Fraction) for v in values):
        raise ValueError("expected a fixed-length row of exact rational coefficients")
    common = lcm(*(Fraction(v).denominator for v in values))
    return tuple(int(common * v) for v in values)


def _ceildiv(num, den):
    return -((-num) // den)


def _square_sublevel(a, b, c):
    if a <= 0:
        raise ValueError("quadratic coefficient must be positive")
    discriminant = b*b - 4*a*c
    if discriminant < 0:
        return None
    s = isqrt(discriminant)
    lo = _ceildiv(-b-s, 2*a)
    hi = (-b+s) // (2*a)
    return (lo, hi) if lo <= hi else None


def _integer_pair(values):
    values = tuple(values)
    if len(values) != 2 or any(type(v) is not int for v in values):
        raise ValueError("expected an integer pair")
    return values


def clip_integer_line(ellipse, walls, normal, section, level, strict=False):
    """Return the exact inclusive interval or None, with no parameter search."""
    if type(level) is not int or type(strict) is not bool:
        raise ValueError("invalid level or strictness")
    a,b,c,d,e,f = _integer_coefficients(ellipse,6)
    if a <= 0 or 4*a*c <= b*b:
        raise ValueError("positive-definite quadratic part required")
    p,q = _integer_pair(normal)
    u,v = _integer_pair(section)
    if p*u+q*v != 1:
        raise ValueError("supplied section is not a Bezout section")
    wall_rows = [_integer_coefficients(row,3) for row in walls]
    x,y = level*u,level*v
    i,j = -q,p
    aa = a*i*i+b*i*j+c*j*j
    bb = (2*a*x+b*y+d)*i+(b*x+2*c*y+e)*j
    cc = a*x*x+b*x*y+c*y*y+d*x+e*y+f+int(strict)
    span = _square_sublevel(aa,bb,cc)
    if span is None:
        return None
    lo,hi = span
    for g,h,w in wall_rows:
        coef = g*i+h*j
        rhs = w-g*x-h*y
        if coef > 0:
            hi = min(hi, rhs // coef)
        elif coef < 0:
            lo = max(lo, _ceildiv(rhs,coef))
        elif rhs < 0:
            return None
    return (lo,hi) if lo <= hi else None


def native_at(normal, section, level, parameter):
    p,q = normal
    u,v = section
    return (level*u-parameter*q,level*v+parameter*p)


def _translated_form(a,b,c,x,y,r):
    return (a,b,c,-2*a*x-b*y,-b*x-2*c*y,a*x*x+b*x*y+c*y*y-r)


def clip_fixtures():
    """Expected coordinates are generated independently of the section basis."""
    center = (100003,107399)
    x,y = center
    level = 13*x-8*y
    # Rational strip spans [level-1/3, level+2/3], incident with one integral line.
    walls = [(-39,24,-3*level+1),(39,-24,3*level+2)]
    form = _translated_form(1,0,1,x,y,500)
    # On that line the native points differ by (8,13), of squared length 233.
    # Thus exactly center-(8,13), center and center+(8,13) survive.
    normal,section = (13,-8),(5,8)
    t0 = (x-level*5)//8
    if native_at(normal,section,level,t0) != center:
        raise ValueError("translated center")
    cases = [
        ("thin strip",form,walls,normal,section,level,False,(t0-1,t0+1)),
        ("parallel wall",form,walls,normal,section,level+1,False,None),
        ("nonintegral slice",form,[(52,-32,4*level+3),(-52,32,-4*level-1)],normal,section,level,False,None),
        ("closed tangent",_translated_form(1,0,1,x,y,25),[(-1,0,-x-5)],(1,0),(1,0),x+5,False,(y,y)),
        ("open tangent",_translated_form(1,0,1,x,y,25),[(-1,0,-x-5)],(1,0),(1,0),x+5,True,None),
        ("closed point",_translated_form(2,-3,3,x,y,0),[],normal,section,level,False,(t0,t0)),
        ("strict point",_translated_form(2,-3,3,x,y,0),[],normal,section,level,True,None),
        ("one-sided floor",_translated_form(1,0,1,-4,-5,50),[(1,3,-16),(-1,-2,15)],(1,0),(1,0),-4,False,(-5,-4)),
        ("fractional coefficients",tuple(Fraction(n,7) for n in _translated_form(1,0,1,0,0,1)),[],(0,-1),(0,-1),0,True,(0,0)),
    ]
    for name,ellipse,guards,n,h,k,strict,answer in cases:
        got = clip_integer_line(ellipse,guards,n,h,k,strict)
        if got != answer:
            raise ValueError((name,got,answer))
    for broken in [(0,0),(5,7)]:
        try:
            clip_integer_line(form,walls,normal,broken,level)
        except ValueError:
            continue
        raise ValueError("corrupt unimodular section accepted")
    return len(cases)


if __name__ == '__main__':
    print(clip_fixtures(), 'exact clip fixtures passed')
