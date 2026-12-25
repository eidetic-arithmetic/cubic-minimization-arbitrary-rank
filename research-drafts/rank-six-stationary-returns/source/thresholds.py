"""Exact decision branches for rational threshold instances. All walls are >= 0."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product, count
from math import gcd, lcm
from exact import Poly, check, eye, inverse, kernel_row, mv, poly, primitive, smith, solve, var


def integral(p):
    d = lcm(*(c.denominator for c in p.values()))
    return d*p


def linear(p,n):
    check(all(len(m)<=1 and all(i<n for i in m) for m in p),"nonaffine wall")
    return [p.get((i,),0) for i in range(n)]


def box_check(n, walls, f, t, B, proofs):
    check(type(B) is int and B>=0 and len(proofs)==2*n,"box metadata")
    for i in range(n):
        for j,sgn in enumerate((-1,1)):
            guards = [*walls,t-f,sgn*var(i)-B]
            refute(n,guards,proofs[2*i+j])


def refute(n,guards,proof):
    total = poly(0)
    for ids,scale,square in proof:
        check(ids==sorted(set(ids)) and all(type(k) is int and 0<=k<len(guards)
              for k in ids),"preordering factors")
        c = Q(scale)
        check(c>0,"square weight")
        h = Poly.read(square)
        check(all(all(k<n for k in m) for m in h),"box variable")
        term = c*h*h
        for k in ids:
            term *= guards[k]
        total += term
    check(total == poly(-1),"outside-box identity")


def bounded_point(n,walls,f,t,B,proofs):
    box_check(n,walls,f,t,B,proofs)
    return next((x for x in product(range(-B,B+1),repeat=n)
                 if all(g.at(x)>=0 for g in walls) and f.at(x)<=t),None)


def cone_proof(guards,n,h):
    """One bounded Stengle search stage. Positive square weights are solved over Q."""
    mon = [m for d in range(h+1) for m in combinations_with_replacement(range(n),d)]
    squares = []
    for coeff in product(range(-h,h+1),repeat=len(mon)):
        nonzero = [a for a in coeff if a]
        if nonzero and nonzero[0]>0 and gcd(*nonzero)==1:
            squares.append(Poly(dict(zip(mon,coeff))))
    terms = {}
    for length in range(len(guards)+1):
        for ids in combinations(range(len(guards)),length):
            factor = poly(1)
            for k in ids:
                factor *= guards[k]
            for square in squares:
                p = factor*square*square
                if p:
                    terms.setdefault(tuple(sorted(p.items())),(list(ids),square))
    keys = list(terms)
    rows = sorted({()} | {m for k in keys for m,c in k})
    columns = [dict(k) for k in keys]
    for size in range(1,min(len(rows),len(keys))+1):
        for sub in combinations(range(len(keys)),size):
            a = [[columns[k].get(m,0) for k in sub] for m in rows]
            v = solve(a,[-int(m==()) for m in rows])
            if v is not None and all(c>0 for c in v):
                return [[terms[keys[k]][0],str(c),terms[keys[k]][1].data()]
                        for k,c in zip(sub,v)]
    return None


def discover_box(n,walls,f,t):
    """Complete on bounded real sublevels, including empty ones. No time bound."""
    for stage in count(1):
        for B in range(1,stage+1):
            h = stage+1-B
            proofs = []
            for i,sgn in product(range(n),(-1,1)):
                cert = cone_proof([*walls,t-f,sgn*var(i)-B],n,h)
                if cert is None:
                    break
                proofs.append(cert)
            if len(proofs)==2*n:
                box_check(n,walls,f,t,B,proofs)
                return B,proofs


def radical(f,n):
    derivatives = [f.derivative(i) for i in range(n)]
    mon = sorted({m for p in derivatives for m in p})
    return kernel_row([[d.get(m,0) for d in derivatives] for m in mon],n)


def sections(n,walls,f,step):
    """Representative for each orbit by moving backward to a wall (or a transversal)."""
    check(n>0 and len(step)==n,"direction dimension")
    v = primitive(step)
    check(not sum((a*f.derivative(i) for i,a in enumerate(v)),poly(0)),"translation changes score")
    gs = [integral(g) for g in walls]
    slopes = [int(sum(a*b for a,b in zip(linear(g,n),v))) for g in gs]
    if not any(s>0 for s in slopes) and any(s<0 for s in slopes):
        v = [-a for a in v]
        slopes = [-s for s in slopes]
    active = [(g,int(s)) for g,s in zip(gs,slopes) if s>0]
    if not active:
        u,_,_ = smith([[x] for x in v])
        row = u[0]
        active = [(sum((a*var(i) for i,a in enumerate(row)),poly(0)),1)]
    for g,period in active:
        a = list(map(int,linear(g,n)))
        _,diag,V = smith([a])
        # The single row U may have sign -1. Read the actual signed coefficient.
        first = sum(a[i]*V[i][0] for i in range(n))
        check(abs(first)==diag[0][0] and first!=0,"slice rank")
        for slack in range(period):
            d = slack-int(g.get((),0))
            if d % first:
                continue
            params = [poly(d//first)]+[var(i) for i in range(n-1)]
            lift = mv(V,params)
            check(g.subst(lift)==poly(slack),"slice identity")
            yield [w.subst(lift) for w in walls],f.subst(lift),lift


def lattice_point(n,walls):
    if not n:
        return () if all(g.at(())>=0 for g in walls) else None
    for gs,_,lift in sections(n,walls,poly(0),eye(n)[-1]):
        x = lattice_point(n-1,gs)
        if x is not None:
            return tuple(int(g.at(x)) for g in lift)
    return None


def verify_domain(n,actual,proposed):
    """Two rational wall systems agree on Z^n iff both differences are empty."""
    for src,dst in ((actual,proposed),(proposed,actual)):
        for g in dst:
            check(lattice_point(n,[*src,-integral(g)-1]) is None,"shared or missing wall")


def split_cosets(n,walls,f,B,k,factors=None):
    """Supply a full-rank integer block basis. Optional factors are keyed by Smith residue."""
    check(0<k<n and len(B)==n and all(len(row)==n and all(type(a) is int for a in row)
          for row in B),"block dimensions")
    U,S,V = smith(B)
    sizes = [S[i][i] for i in range(n)]
    check(all(s>0 for s in sizes),"block rank")
    Uinv = inverse(U)
    z = [var(i) for i in range(n)]
    left = z[:k]+[poly(0)]*(n-k)
    right = [poly(0)]*k+[var(i) for i in range(n-k)]
    for residue in product(*(range(s) for s in sizes)):
        r = mv(Uinv,residue)
        lift = [p+c for p,c in zip(mv(B,z),r)]
        guards = [g.subst(lift) for g in walls]
        if lattice_point(n,guards) is None:
            continue
        value = f.subst(lift)
        f1 = value.subst(left)
        f2 = value.subst(right)-value.at([0]*n)
        embed = [var(k+i) for i in range(n-k)]
        check(f1+f2.subst(embed)==value,"mixed score")
        if factors is None:
            gs1,gs2,mixed = [],[],[]
            for g in guards:
                vs = {i for m in g for i in m}
                if all(i<k for i in vs):
                    gs1.append(g)
                elif all(i>=k for i in vs):
                    gs2.append(g.subst(right))
                else:
                    mixed.append(g)
            if mixed:
                verify_domain(n,guards,[*gs1,*(g.subst(embed) for g in gs2)])
        else:
            gs1,gs2 = factors[residue]
            for g in gs1:
                linear(g,k)
            for g in gs2:
                linear(g,n-k)
            verify_domain(n,guards,[*gs1,*(g.subst(embed) for g in gs2)])
        yield residue, lift, (k,gs1,f1),(n-k,gs2,f2)


def product_point(n,walls,f,t,B,k,decide,factors=None):
    """decide(dim,walls,score,threshold) returns a lattice point or None."""
    for _,lift,left,right in split_cosets(n,walls,f,B,k,factors):
        seeds = [lattice_point(dim,g) for dim,g,p in (left,right)]
        if any(x is None for x in seeds):
            continue
        dim,g,p = left
        D = lcm(*(c.denominator for c in p.values()))
        top = int(D*p.at(seeds[0]))
        gap = 1
        while decide(dim,g,p,Q(top-gap,D)) is not None:
            gap *= 2
        lo,hi = top-gap,top
        while hi-lo>1:
            mid = (hi+lo)//2
            if decide(dim,g,p,Q(mid,D)) is None:
                lo=mid
            else:
                hi=mid
        x = decide(dim,g,p,Q(hi,D))
        check(x is not None,"inconsistent threshold oracle")
        y = decide(*right,t-Q(hi,D))
        if y is not None:
            return tuple(int(a.at((*x,*y))) for a in lift)
    return None


def threshold(n,walls,f,t,plan):
    """Run a supplied finite rule or rule provider. Inapplicability raises, never returns NO."""
    if n==0:
        return () if all(g.at(())>=0 for g in walls) and f.at(())<=t else None
    rule = plan(n,walls,f,t)
    if rule[0]=="real-box":
        from real_signs import real_box
        B=real_box(n,walls,f,t)
        return next((point for point in product(range(-B,B+1),repeat=n)
                     if all(g.at(point)>=0 for g in walls) and f.at(point)<=t),None)
    if rule[0]=="line":
        from frames import polynomial_return
        check(n==1,"line dimension")
        for orientation in (-1,1):
            _,_,x=polynomial_return([orientation*var(0)],[*walls,t-f],1,{(0,)})
            if x is not None:
                return x
        return None
    if rule[0]=="pell-cover":
        from frames import pell_return
        check(n==2 and rule[1],"Pell cover dimension")
        outside=poly(1)
        for D,N,unit in rule[1]:
            check(type(D) is int and type(N) is int,"norm data")
            outside*=var(0)**2-D*var(1)**2-N
        refute(n,[*walls,t-f,outside**2-1],rule[2])
        for D,N,unit in rule[1]:
            for branch in pell_return(D,N,unit,[*walls,t-f]):
                if branch["first"] is not None:
                    return tuple(branch["first"][1])
        return None
    if rule[0]=="box":
        return bounded_point(n,walls,f,t,*rule[1:])
    if rule[0]=="discover":
        return bounded_point(n,walls,f,t,*discover_box(n,walls,f,t))
    if rule[0]=="radical":
        v = radical(f,n) if len(rule)==1 else rule[1]
        check(v is not None,"trivial translation radical")
        for gs,p,lift in sections(n,walls,f,v):
            z = threshold(n-1,gs,p,t,plan)
            if z is not None:
                return tuple(int(a.at(z)) for a in lift)
        return None
    if rule[0]=="split":
        return product_point(n,walls,f,t,rule[1],rule[2],
                             lambda d,g,p,s: threshold(d,g,p,s,plan),
                             rule[3] if len(rule)>3 else None)
    raise ValueError("unsupported threshold branch")
