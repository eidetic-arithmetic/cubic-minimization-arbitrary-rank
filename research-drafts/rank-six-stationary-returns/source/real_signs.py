"""Elementary real quantifier elimination by exact sign tables on the real line.

A finite family of specialized univariate polynomials is handled by induction on
its degree multiset. Only signs of lower-variable coefficient polynomials are
requested. Quantifiers discover these requests lazily on realized cells.
"""
from exact import Poly,check,poly,var


def key(p):
    return tuple(sorted(p.items()))


def univariate(p,i):
    c=[]
    for mon,a in p.items():
        check(not mon or mon[-1]<=i,"quantifier variable order")
        d=mon.count(i)
        while len(c)<=d:
            c.append(poly(0))
        base=mon[:-d] if d else mon
        c[d]=c[d]+Poly({base:a})
    return c


def line_chart(polys,sgn):
    """Cells alternate open interval / point / open interval. Entries are signs."""
    def trim(p):
        p=list(p)
        while p and not sgn(p[-1]):
            p.pop()
        return p
    ps=[trim(p) for p in polys]
    constants={i:(sgn(p[0]) if p else 0) for i,p in enumerate(ps) if len(p)<=1}
    active=[i for i in range(len(ps)) if i not in constants]
    if not active:
        return [[constants[i] for i in range(len(ps))]]
    if constants:
        sub=line_chart([ps[i] for i in active],sgn)
        return [[constants[i] if i in constants else row[active.index(i)]
                 for i in range(len(ps))] for row in sub]
    # Proportional inputs cut the same cells. Remove them before adjoining derivatives.
    distinct=[]; seen={}; refs=[]
    for p in ps:
        t=next(v for c in p if c for v in c.values())
        norm=[c*(1/t) for c in p]
        ident=tuple(key(c) for c in norm)
        if ident not in seen:
            seen[ident]=len(distinct)
            distinct.append(norm)
        refs.append((seen[ident],1 if t>0 else -1))
    if len(distinct)<len(ps):
        return [[s*row[i] for i,s in refs] for row in line_chart(distinct,sgn)]
    top=max(range(len(ps)),key=lambda i:len(ps[i]))
    p=ps[top]
    others=ps[:top]+ps[top+1:]
    nodes=others+[[j*p[j] for j in range(1,len(p))]]
    def remainder(q):
        r=p[:]
        sign=1
        while len(r)>=len(q):
            d=len(r)-len(q)
            lead=r[-1]
            r=[q[-1]*c for c in r]
            for j,c in enumerate(q):
                r[d+j]=r[d+j]-lead*c
            r=trim(r)
            sign*=sgn(q[-1])
        return [sign*c for c in r]
    # Constant derivative has no root. Its pseudo-remainder is identically zero.
    rest=line_chart(nodes+[remainder(q) if len(q)>1 else [] for q in nodes],sgn)
    h=len(nodes)
    roots=[j for j in range(1,len(rest),2)
           if any(len(q)>1 and not rest[j][i] for i,q in enumerate(nodes))]
    root_sign=[]
    for j in roots:
        i=next(i for i,q in enumerate(nodes) if len(q)>1 and not rest[j][i])
        root_sign.append(rest[j][h+i])
    lead=sgn(p[-1])
    ends=[lead*(-1)**(len(p)-1),*root_sign,lead]
    result=[]
    def insert(row,s):
        other=row[:len(others)]
        return other[:top]+[s]+other[top:]
    for i,(left,right) in enumerate(zip(ends,ends[1:])):
        cell=rest[roots[i-1]+1 if i else 0]
        if left*right<0:
            result.extend(insert(cell,s) for s in (left,0,right))
        else:
            check(left or right,"inconsistent monotone interval")
            result.append(insert(cell,left or right))
        if i<len(roots):
            result.append(insert(rest[roots[i]],right))
    # Extra critical points are harmless and preserve alternation.
    return result


class Need(Exception):
    def __init__(self,owner,p):
        self.owner=owner
        self.p=p


def decide(quantifiers,predicate):
    """Variables in outside-to-inside order, predicate takes an exact sign callback."""
    def level(i,base):
        if i==len(quantifiers):
            return predicate(base)
        universal=quantifiers[i]=="forall"
        check(universal or quantifiers[i]=="exists","quantifier")
        owner=object()
        polys=[]; indices={}
        while True:
            chart=line_chart([univariate(p,i) for p in polys],base)
            try:
                for row in chart:
                    def sign(p):
                        p=poly(p)
                        if not any(i in mon for mon in p):
                            return base(p)
                        k=key(p)
                        if k not in indices:
                            raise Need(owner,p)
                        return row[indices[k]]
                    answer=level(i+1,sign)
                    if answer!=universal:
                        return answer
                return universal
            except Need as missing:
                if missing.owner is not owner:
                    raise
                indices[key(missing.p)]=len(polys)
                polys.append(missing.p)
    def ground(p):
        check(all(not mon for mon in p),"unbound real variable")
        t=p.get((),0)
        return (t>0)-(t<0)
    return level(0,ground)


def real_recession(n,walls,f,t):
    radius=var(0)
    spatial=[var(i+1) for i in range(n)]
    gs=[g.subst(spatial) for g in walls]
    value=f.subst(spatial)
    def unbounded(predicate):
        def query(sign):
            return (sign(radius)<=0 or
                    (all(sign(g)>=0 for g in gs) and predicate(sign)))
        return decide(["forall"]+["exists"]*n,query)
    if unbounded(lambda sign:sign(value+radius)<0):
        return "negative real escape"
    if unbounded(lambda sign:sign(value-t)<=0 and any(sign(s*x-radius)>0
                 for x in spatial for s in (-1,1))):
        return "bounded below with unbounded real sublevel"
    return "bounded real sublevel"



def exterior(n,walls,f,t,B):
    check(type(B) is int and B>=0,"real box radius")
    return decide(["exists"]*n,lambda sign:all(sign(g)>=0 for g in walls) and
                  sign(f-t)<=0 and any(sign(s*var(i)-B)>=0 for i in range(n) for s in (-1,1)))


def real_box(n,walls,f,t):
    check(real_recession(n,walls,f,t)=="bounded real sublevel","unbounded real sublevel")
    B=1
    while exterior(n,walls,f,t,B):
        B*=2
    return B
