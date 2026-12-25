"""Replay typed composition traces in a supplied, selected explicit field.

The final project operation records a relation/query obligation. It never treats an
unanswered oracle as a truth value. Polynomial encodings follow exact.Poly.data.
"""
from fractions import Fraction as Q
import json
from algebra import Field,trace_field
from exact import Poly,check,poly,var
from thresholds import linear


def normal(K,p,n):
    out=poly(0)
    powers={0:[Q(1)]}
    for m,c in p.items():
        check(all(0<=i<=n for i in m),"coefficient or coordinate index")
        k=m.count(n)
        if k not in powers:
            powers[k]=K.red([0]*k+[1])
        base=tuple(i for i in m if i<n)
        for j,a in enumerate(powers[k]):
            out+=Poly({base+(n,)*j:c*a})
    return out


def replay(doc, costs=False):
    K=Field(*doc["field"])
    fields={}
    for name,(definition,interval,img) in doc["embeddings"].items():
        source=Field(definition,interval)
        image=list(map(Q,img))
        K.embedding(source,image)
        fields[name]=(source,image)
    states=[]
    ledger=[]
    details=[]
    for idx,node in enumerate(doc["steps"]):
        op=node["op"]
        parents=node.get("parents",[])
        check(all(type(i) is int and 0<=i<idx for i in parents),"trace dependency")
        inputs=[states[i] for i in parents]
        check(all(s is not None for s in inputs),"projected relation used as score")
        cost=0
        margin=None
        height=None
        congr=[]
        if op=="input":
            check(not parents,"leaf parent")
            kinds=node["kinds"]
            n=len(kinds)
            check(all(k in ("Z","R") for k in kinds),"coordinate sort")
            walls=[Poly.read(g) for g in node["walls"]]
            for g in walls:
                linear(g,n)
            fs=[]
            if node.get("source")=="compact":
                values=trace_field(K,node["gates"])
                for terms in node["circuit_scores"]:
                    p=poly(0)
                    for m,gate in terms:
                        check(0<=gate<len(values) and len(m)<=2 and
                              all(type(i) is int and 0<=i<n for i in m),"compact coefficient")
                        for j,a in enumerate(values[gate]):
                            p+=Poly({tuple(sorted(m))+(n,)*j:a})
                    fs.append(p)
            else:
                source,image=fields[node["source"]]
                theta=sum((c*var(n)**i for i,c in enumerate(image)),poly(0))
                for raw in node["scores"]:
                    p=Poly.read(raw)
                    check(all(all(i<=n for i in m) and len(m)-m.count(n)<=
                              (3 if len(source.f)==2 else 2) for m in p),"score degree")
                    fs.append(normal(K,p.subst([*(var(i) for i in range(n)),theta]),n))
        elif op=="product":
            s,t=inputs
            k1,f1,g1,c1=s
            k2,f2,g2,c2=t
            kinds=k1+k2
            n=len(kinds)
            left=[*(var(i) for i in range(len(k1))),var(n)]
            right=[*(var(i+len(k1)) for i in range(len(k2))),var(n)]
            fs=[p.subst(left) for p in f1]+[p.subst(right) for p in f2]
            walls=[p.subst(left) for p in g1]+[p.subst(right) for p in g2]
            congr=[p.subst(left) for p in c1]+[p.subst(right) for p in c2]
        else:
            (state,)=inputs
            old,fs,walls,congr=state
            kinds=old[:]
            n=len(kinds)
            if op=="sum":
                fs=[sum(fs,poly(0))]
            elif op=="affine":
                kinds=node["kinds"]
                n=len(kinds)
                check(all(k in ("Z","R") for k in kinds),"coordinate sort")
                phi=[Poly.read(p) for p in node["map"]]
                check(len(phi)==len(old),"map dimensions")
                for p in phi:
                    linear(p,n)
                congr=[p.subst(phi) for p in congr]+[p for p,k in zip(phi,old) if k=="Z"]
                # Retain the entire native integrality condition, including mixed real maps.
                congr=[p for p in congr if any(c.denominator!=1 or any(kinds[i]=="R"
                       for i in m) for m,c in p.items())]
                walls=[p.subst(phi) for p in walls]
                fs=[p.subst([*phi,var(n)]) for p in fs]
            elif op=="schur":
                l=node["eliminate"]
                check(0<l<=n and old[-l:]==["R"]*l and len(fs)==1,"Schur types")
                k=n-l
                for p in [*walls,*congr]:
                    check(all(all(i<k for i in m) for m in p),"constrained Schur fiber")
                S=Poly.read(node["residual"])
                center=[Poly.read(p) for p in node["center"]]
                check(len(center)==l and all(all(all(i<=k for i in m) and
                    len(m)-m.count(k)<=1 for m in p) for p in center),"Schur center")
                check(all(all(i<=k for i in m) and len(m)-m.count(k)<=2 for m in S),"Schur score")
                expand=[*(var(i) for i in range(k)),var(n)]
                errors=[var(k+i)-p.subst(expand) for i,p in enumerate(center)]
                rhs=S.subst(expand)
                for weight,row in node["squares"]:
                    w=list(map(Q,weight))
                    check(K.sign(w)>=0 and len(row)==l,"Schur diagonal guard")
                    # Coefficients of each row are elements of the common real field.
                    form=poly(0)
                    for a,e in zip(row,errors):
                        form+=sum((Q(c)*var(n)**i for i,c in enumerate(a)),poly(0))*e
                    rhs+=sum((c*var(n)**i for i,c in enumerate(w)),poly(0))*form**2
                check(normal(K,rhs-fs[0],n)==poly(0),"square completion identity")
                kinds=old[:k]; fs=[normal(K,S,k)]
            elif op=="project":
                h=node["hide"]
                check(len(fs)==1 and 0<h<=n and old[-h:]==["Z"]*h,"projection type")
                kinds=old[:-h]
                mode=node["mode"]
                if mode=="witness":
                    pt=list(map(Q,node["point"]))
                    check(len(pt)==n and all(k!="Z" or x.denominator==1 for k,x in zip(old,pt))
                          and all(p.at(pt)>=0 for p in walls) and
                          all(p.at(pt).denominator==1 for p in congr),"projected domain witness")
                    check(list(map(Q,node["visible"]))==pt[:-h],"visible query")
                    reduced=normal(K,fs[0].subst([*pt,var(0)])-Q(node["level"]),0)
                    coeff=[reduced.get((0,)*j,0) for j in range(len(K.f)-1)]
                    sign=K.sign(coeff)
                    margin=[str(-a) for a in coeff]
                    height=max((abs(int(a)).bit_length() for k,a in zip(old,pt) if k=="Z"),default=0)
                    check(node["relation"] in ("<","<=") and
                          (sign<0 if node["relation"]=="<" else sign<=0),"threshold witness")
                else:
                    check(mode=="oracle","unknown projection proof rule")
                    cost=1
            else:
                raise ValueError("unknown trace operation")
        if op!="project":
            fs=[normal(K,p,len(kinds)) for p in fs]
            for p in fs:
                degree=max((len(m)-m.count(len(kinds)) for m in p),default=0)
                check(degree<=2 or (degree==3 and all(len(kinds) not in m for m in p)),
                      "scalar sum exceeds typed language")
            check([p.data() for p in fs]==node["result"],"claimed score")
            states.append((kinds,fs,walls,congr))
        else:
            states.append(None)
        ledger.append([op,kinds.count("Z"),kinds.count("R"),len(walls),len(congr),cost])
        wire=lambda obj:len(json.dumps(obj,sort_keys=True,separators=(",",":"),ensure_ascii=True).encode())
        proofkeys={"result","center","squares","residual","point"}
        payload={a:v for a,v in node.items() if a not in proofkeys}
        evidence={a:v for a,v in node.items() if a in proofkeys}
        details.append(dict(operation=op,node_bytes=wire(node),specification_bytes=wire(payload),
                       evidence_bytes=wire(evidence),point_max_magnitude_bits=height,
                       margin_power_basis=margin,expanded_field_degree=len(K.f)-1,
                       integer_coordinates=kinds.count("Z"),real_coordinates=kinds.count("R"),
                       queries=cost))
    check(ledger==doc["ledger"],"trace ledger")
    return details if costs else ledger



def integer_zero_fiber(K,n,forms,walls):
    """Given positive-weight affine squares, solve their common zero on native Z^n."""
    from math import lcm
    from exact import mv,smith
    from thresholds import lattice_point
    rows=[]; rhs=[]
    for form in forms:
        p=normal(K,form,n)
        check(all(len(m)-m.count(n)<=1 for m in p),"nonlinear equality fiber")
        for j in range(len(K.f)-1):
            a=[p.get((i,)+(n,)*j,Q(0)) for i in range(n)]
            b=-p.get((n,)*j,Q(0))
            if any(a) or b:
                den=lcm(*(x.denominator for x in [*a,b]))
                rows.append([int(den*x) for x in a]);rhs.append(int(den*b))
    if not rows:
        return lattice_point(n,walls)
    if not n:
        return None
    U,S,V=smith(rows)
    beta=mv(U,rhs)
    rank=sum(S[i][i]!=0 for i in range(min(len(rows),n)))
    if any(beta[i]%S[i][i] for i in range(rank)) or any(beta[rank:]):
        return None
    free=[poly(beta[i]//S[i][i]) for i in range(rank)]+[var(i) for i in range(n-rank)]
    lift=mv(V,free)
    point=lattice_point(n-rank,[w.subst(lift) for w in walls])
    return tuple(int(p.at(point)) for p in lift) if point is not None else None
