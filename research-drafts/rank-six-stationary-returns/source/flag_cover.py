"""Finite rational linear stage after the real flag cells have been computed.

Each cell supplies vectors spanning all of its component directions. Each vector
coordinate lists rational coefficients in an ordered Q-basis of one real field.
Scaling a vector by a nonzero real number leaves its row annihilator unchanged.
The caller must justify the cells and the exhaustiveness of their spans. The
examples below do that from their stated explicit parametrizations.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm


def equations(cell, dimension):
    rows=[]
    for vector in cell:
        if len(vector)!=dimension:
            raise ValueError("flag component dimension")
        for j in range(max((len(a) for a in vector),default=0)):
            row=tuple(Fraction(a[j]) if j<len(a) else Fraction(0) for a in vector)
            if any(row):
                rows.append(row)
    return rows


def annihilator(rows, dimension):
    """Canonical rational reduced row echelon form and integral kernel generators."""
    a=[list(row) for row in rows if any(row)]
    pivots=[]
    for col in range(dimension):
        n=len(pivots)
        i=next((k for k in range(n,len(a)) if a[k][col]),None)
        if i is None:
            continue
        a[n],a[i]=a[i],a[n]
        scale=a[n][col]
        a[n]=[Fraction(x)/scale for x in a[n]]
        for k in range(len(a)):
            if k!=n:
                factor=a[k][col]
                a[k]=[x-factor*y for x,y in zip(a[k],a[n])]
        pivots.append(col)
    result=[]
    for j in range(dimension):
        if j in pivots:
            continue
        v=[Fraction(int(i==j)) for i in range(dimension)]
        for k,col in enumerate(pivots):
            v[col]=-a[k][j]
        den=lcm(*(c.denominator for c in v))
        w=[int(c*den) for c in v]
        g=gcd(*w)
        result.append([x//g for x in w])
    return result


def covers(cells, dimension, readings):
    if any(len(row)!=dimension or not any(row) for row in readings):
        raise ValueError("invalid slab reading")
    for cell in cells:
        eq=equations(cell,dimension)
        if not any(all(sum(x*y for x,y in zip(a,h))==0 for a in eq) for h in readings):
            return False
    return True


def minimum_rows(cells,dimension):
    """Minimum calibration on these cells, or None if a cell has zero annihilator."""
    if dimension<1:
        raise ValueError("invalid dimension")
    eq=[equations(cell,dimension) for cell in cells]
    if any(not annihilator(rows,dimension) for rows in eq):
        return None
    blocks={}
    for k in range(1,len(eq)+1):
        for group in combinations(range(len(eq)),k):
            basis=annihilator([row for i in group for row in eq[i]],dimension)
            if basis:
                blocks[sum(1<<i for i in group)]=tuple(basis[0])

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return ()
        first=mask & -mask
        return min(((h,)+solve(mask^b) for b,h in blocks.items()
                    if b&first and b&mask==b),key=lambda c:(len(c),c))
    return [list(row) for row in solve((1<<len(eq))-1)]


def _r(*coordinates):
    return [[v] for v in coordinates]


def verify_flag_cover():
    """Return JSON-compatible exact regression data; raises on a failed condition."""
    def insist(test,label):
        if not test:
            raise ValueError(label)
    cells=[[_r(1,t,t*t)] for t in range(5)]
    # On the five rational rays h is a nonzero polynomial in t of degree <=2.
    # Each reading covers at most two rays. Three rows are therefore necessary.
    rows=minimum_rows(cells,3)
    insist(len(rows)==3 and covers(cells,3,rows),"five-ray optimum")
    insist(all(not covers(cells,3,rows[:i]+rows[i+1:]) for i in range(3)),
           "one-row deletion accepted")
    # One analytic component (cos(s),sin(s),0), 0<s<pi/2, has both sampled
    # component directions below, spanning its plane. A second component is e3.
    plane=[_r(3,4,0),_r(4,3,0)]
    line=[_r(0,0,1)]
    both=minimum_rows([plane,line],3)
    insist(len(both)==2 and covers([plane,line],3,both),"two components")
    insist(not covers([plane,line],3,[[4,-3,0],[3,-4,0]]),
           "splitting a connected flag cell incorrectly")
    # (1,sqrt(3))/2 is a unit vector. No nonzero rational row kills both
    # coefficients in the independent basis 1,sqrt(3).
    irrational=[[[1],[0,1]]]
    insist(minimum_rows([irrational],2) is None,"irrational full carrier")
    # The parabola (s^2,s) gives first e1, then e2 at an unbounded smaller scale.
    first=[_r(1,0)]
    parabola=first+[_r(0,1)]
    insist(minimum_rows([first],2)==[[0,1]] and minimum_rows([parabola],2) is None,
           "missing parabolic second scale")
    insist(minimum_rows([],3)==[],"bounded core")
    return {"five_ray_minimum":len(rows),"five_ray_rows":rows,
            "analytic_plane_and_line":both,"irrational_line_has_cover":False,
            "parabola_has_cover":False,"first_scale_only":[0,1],"empty_cells":[]}


if __name__=="__main__":
    print(verify_flag_cover())
