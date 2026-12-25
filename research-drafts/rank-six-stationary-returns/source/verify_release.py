#!/usr/bin/env python3
"""Rebuild and check the release, or replay a supplied trace or JSON certificate."""
import argparse
import copy
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import sys

from farey_navigation import boundary_tests, navigation_tests
from farey_patterns import check_pattern_fixture
from coupled_norms import two_clock_checks
from reducible_levels import reducible_level_checks
from curve_return import septic_cover_fixture
from flag_cover import verify_flag_cover
from rank_six_fibers import rank_fiber_checks
from cubic_tangency import tangency_checks
from radical_separation import stieltjes_tests
from one_cap_basis import one_scale_exact_fixtures
from ellipse_line_clips import clip_fixtures
from sextic_norm_returns import sextic_norm_checks
from same_field_returns import run_many_clock_checks
from finite_curvature import curvature_slice_checks
from odd_modular_windows import odd_window_tests
from hessian_pencils import pencil_tests
from rational_ellipse import whole_fixtures
from degree_seven import check_degree_seven
from arbitrary_sextic import check_arbitrary_sextic
from norm_centroid import check_centroid
from sextic_perturbations import check_sextic_perturbations
from sextic_quadratic_transport import check_nonsync_quadratic
from synchronized_perturbations import check_sync_perturbations
from split_centroid import check_split_centroid
from algebra import Field,trace_field
from exact import Poly,check,eye,inverse,mm,poly,smith,var
from frames import pell_return,polynomial_return,spectral_return
from observation import replay,integer_zero_fiber
from real_signs import decide,real_recession,real_box,exterior
from residual import generate,verify_pair,icbrt
from thresholds import (bounded_point,box_check,discover_box,lattice_point,product_point,
                        radical,refute,sections,split_cosets,threshold,verify_domain)

HERE=Path(__file__).resolve().parent
CUBIC=[[-2,0,0,1],[1,2]]
x,y,z=map(var,range(3))


def encode(data):
    return (json.dumps(data,sort_keys=True,indent=2,ensure_ascii=True)+"\n").encode()


def rank(rows):
    piv={}
    for row in rows:
        row=list(map(Q,row))
        for i in sorted(piv):
            if row[i]:
                row=[a-row[i]*b for a,b in zip(row,piv[i])]
        i=next((i for i,a in enumerate(row) if a),None)
        if i is not None:
            piv[i]=[a/row[i] for a in row]
    return len(piv)


def bridge_data():
    mod=(6,10,15,30)
    ghost=lambda n:2*(n//30)+int(n%30>=12)+int(n%30>=18)
    rows=[]
    for i,j in product(range(30),repeat=2):
        if all(i%m+j%m<m for m in mod):
            check(ghost(i)+ghost(j)==ghost(i+j),"ghost relation")
            r=[0]*31
            r[i]+=1; r[j]+=1; r[(i+j)%30]-=1; r[30]-=(i+j)//30
            rows.append(r)
    check(ghost(12)-ghost(11)!=ghost(6)-ghost(5),"ghost is marked")
    check(all((12//m-11//m)==(6//m-5//m) for m in mod),"floor jump")
    dimension=31-rank(rows)
    check(dimension==6,"ghost rank")
    calibration=[1,6,10,12,15,30]
    evals=[[n,*(n//d for d in mod),ghost(n)] for n in calibration]
    check(all(v.denominator==1 for row in inverse(evals) for v in row),"ghost integral calibration")
    def profile(mat,p):
        _,s,_=smith(mat)
        result=Counter()
        for i,row in enumerate(s):
            if i>=len(row) or not row[i]:
                continue
            v,e=row[i],0
            while v%p==0:
                e+=1;v//=p
            result[e]+=1
        return dict(sorted(result.items()))
    a=[[2,0],[0,12]]
    b=[[3,0],[0,6]]
    tensor=[[u*v for u in r for v in s] for r in a for s in b]
    direct=[r+[0,0] for r in a]+[[0,0]+s for s in b]
    profiles={}
    for p in (2,3):
        pa,pb=profile(a,p),profile(b,p)
        prod=Counter()
        for e,v in pa.items():
            for f,w in pb.items():
                prod[e+f]+=v*w
        check(profile(tensor,p)==prod and profile(direct,p)==Counter(pa)+Counter(pb),"Smith laws")
        profiles[str(p)]={k:[[i,v] for i,v in sorted(j.items())] for k,j in
                          (("A",pa),("B",pb),("tensor",prod),("sum",profile(direct,p)))}
    vals=Counter(((i+j)//2,(k+l)//2) for i,j,k,l in product((-1,1),repeat=4))
    def one(a,b):
        return sum(w*abs(a*p+b*q) for (p,q),w in vals.items())
    def two(c):
        return sum(w*v*abs(c[0]*p*r+c[1]*p*s+c[2]*q*r+c[3]*q*s)
                   for (p,q),w in vals.items() for (r,s),v in vals.items())
    singles=[min(one(i,c-i) for i in range(-5,6)) for c in (1,3)]
    # One isolated column costs 4|a|; two isolated columns cost 16|a_ij|.
    best=136; checked=0
    for a,b,c in product(range(-8,9),repeat=3):
        arr=(a,b,c,3-a-b-c)
        if sum(map(abs,arr))<=8:
            checked+=1
            best=min(best,two(arr))
    check(best==two([1,1,1,0])==136 and singles==[8,20],"tensor lower certificate")
    # An actual second generator for the same ordered cubic field.
    K=Field(*CUBIC)
    K.embedding(Field([-4,0,0,1],[1,2]),[0,0,1])
    from math import isqrt
    radicands=[2,3,5,7,11,13,17,19,23,29,31,37]
    check(len(set(radicands))==12 and all(p>=2 and all(p%q for q in range(2,isqrt(p)+1))
                                          for p in radicands),"prime valuation pivots")
    return dict(fields=dict(shared_degrees=[3,3,3],independent_prime_radicands=radicands,
                            common_degree=3**len(radicands),cube_class_pivots=[1]*12),
                ghost=dict(relations=len(rows),rank=dimension,jumps=[0,1],calibration=calibration,values=evals),smith=profiles,
                tensor=dict(paired_arrays=checked,joint=best,pure=singles[0]*singles[1]))


def trace_data():
    alpha=z
    f=(y-alpha*x)**2+x*x
    inp=lambda kinds,source,fs,walls:dict(op="input",kinds=kinds,source=source,
        scores=[v.data() for v in fs],walls=[g.data() for g in walls],result=[v.data() for v in fs])
    steps=[inp(["Z","R"],"cubic",[f],[x]),
           dict(op="schur",parents=[0],eliminate=1,center=[(x*y).data()],residual=(x*x).data(),
                squares=[[["1"],[["1"]]]],result=[(x*x).data()]),
           dict(op="affine",parents=[1],kinds=["Z"],map=[(Q(1,2)*x).data()],
                result=[(Q(1,4)*x*x).data()]),
           inp(["Z"],"rational",[(x-1)**2],[x]),
           dict(op="product",parents=[2,3],result=[(Q(1,4)*x*x).data(),((y-1)**2).data()]),
           dict(op="sum",parents=[4],result=[(Q(1,4)*x*x+(y-1)**2).data()]),
           dict(op="project",parents=[5],hide=1,mode="witness",point=["2","1"],
                visible=["2"],level="1",relation="<="),
           dict(op="project",parents=[5],hide=1,mode="oracle"),
           dict(op="input",kinds=["Z"],source="compact",walls=[],
                gates=[["rat","2"],["cbrt",0,["0","1"]],["div",1,1,["1"]]],
                circuit_scores=[[[[0,0],2],[[0],1]]],result=[(x*x+x*y).data()])]
    ledger=[["input",1,1,1,0,0],["schur",1,0,1,0,0],["affine",1,0,1,1,0],
            ["input",1,0,1,0,0],["product",2,0,2,1,0],["sum",2,0,2,1,0],
            ["project",1,0,2,1,0],["project",1,0,2,1,1],["input",1,0,0,0,0]]
    return dict(field=CUBIC,embeddings={"cubic":[*CUBIC,["0","1"]],
        "rational":[[0,1],[-1,1],["0"]]},steps=steps,ledger=ledger)


def threshold_data():
    # -3=(1-x²-y²)+(signed x-2)^2+y²+4(signed x-2).
    proofs=[]
    for axis,other in ((x,y),(y,x)):
        for sign in (-1,1):
            proofs.append([[[0],"1/3",poly(1).data()],[[],"1/3",(sign*axis-2).data()],
                           [[],"1/3",other.data()],[[1],"4/3",poly(1).data()]])
    witness=bounded_point(2,[],x*x+y*y,1,2,proofs)
    # A two-sided strip also tests a nonprimitive wall normal.
    walls=[2*x-3*y,4-2*x+3*y,y]
    f=(2*x-3*y)**2
    v=radical(f,2)
    slices=list(sections(2,walls,f,v))
    lineplan=lambda n,g,f,t: ("radical",) if n==2 else ("line",)
    representative=threshold(2,walls,f,0,lineplan)
    check(representative is not None and f.at(representative)==0,"radical witness")
    gauge=list(sections(2,[x],x*x,[0,1]))
    check(len(gauge)==1 and gauge[0][2][1]==poly(0),"free transversal")
    B=[[1,1],[1,-1]]
    fs=x*x+y*y
    factorplan=lambda n,g,p,t: ("split",B,1) if n==2 else ("line",)
    # The domain in chart coordinates is a product, with x+y and x-y odd or even together.
    gs=[x+y-1,x-y-1,5-x-y,5-x+y]
    result=threshold(2,gs,fs,1,factorplan)
    fail=threshold(2,gs,fs,0,factorplan)
    reps=[list(j) for j,_,_,_ in split_cosets(2,gs,fs,B,1)]
    check(result==(1,0) and fail is None and len(reps)==2,"compatible product")
    nonsplit=x*y*y+y
    check(radical(nonsplit,2) is None and nonsplit.at((513,0))==0,"indecomposable end")
    # Exact boundary guard for all norm-terminal branches, not just a lucky seed.
    norm=x*x-2*y*y-1
    level_slack=-norm*(y+2)
    pell=pell_return(2,1,[3,2],[x,y-100,level_slack,-level_slack],5,[(2,2),(3,2)])
    yes=[r for r in pell if r["first"] is not None]
    check(yes and all(r["tail_signs"][-2:]==[0,0] for r in pell),"stationary equality")
    # Norm-incompatible residue even though all real threshold comparisons allow it.
    no=pell_return(2,1,[3,2],[x,y-100],5,[(0,0)])
    check(all(r["first"] is None for r in no),"residue obstruction")
    # A full covered input: y=0, x=1. Off-curve Positivstellensatz by telescoping.
    # Also exercises positive dimensional domain and a globally bounded-below score.
    F=x*x-2*y*y-1
    # With x>=1, 1-x>=0, y>=0, -y>=0, the quadratic products -F^2
    # can be expressed by the preordering of opposite pairs of linear walls.
    # F=(x-1)(x+1)-2y²; -F² = -(x-1)F(x+1)+2y(yF).
    cover=[[[5],"1",poly(1).data()]]
    for pos,neg,h in ((0,1,-F*(x+1)),(2,3,2*y*F)):
        cover += [[[pos],"1/4",(h+1).data()],[[neg],"1/4",(h-1).data()]]
    full=threshold(2,[x-1,1-x,y,-y],x*x,1,lambda *args:("pell-cover",[(2,1,[3,2])],cover))
    check(full==(1,0),"global cover")
    # z(k)=(2^k,k,(2^k)^2); cancellation of two exponentially growing terms.
    coords=[{((2,),0):(1,)},{((1,),1):(1,)},{((4,),0):(1,)}]
    spec=spectral_return(Field(*CUBIC),[[2,0,0],[0,1,0],[0,0,4]],[0,1,0],[1,0,1],
                         coords,[z-x*x,x*x-z,x-3*y-1,y-5],3,{(1,0,1)})
    check(spec["first"]==[6,[64,6,4096]] and spec["tail_signs"]==[0,0,1,1],
          "spectral equality and residue")
    return dict(box=dict(B=2,proofs=proofs,witness=list(witness)),
                radical=dict(step=v,slices=len(slices),witness=list(representative),transversals=len(gauge)),
                split=dict(basis=B,cosets=reps,witness=list(result),below=fail),
                norm=dict(yes=pell,no=no,cover=cover,global_witness=list(full)),spectral=spec,
                end=dict(radical=None,fiber="y=0",positive_y_bound="floor(t)"))


def rounding_data():
    # At integer (x,y), q=(x-alpha*y)^2-1 is integral over Z.
    # Each conjugate is bounded by (3B)^2+1; norm bounds the nonzero gap.
    K=Field(*CUBIC)
    B=4
    U=9*B*B+1
    eta=Q(1,1<<(U**2).bit_length())
    delta=eta/Q(1<<(64*(1+B)**2).bit_length())
    scale=16*delta.denominator
    approx1=Q(icbrt(2*scale**3),scale)
    approx2=Q(icbrt(4*scale**3),scale)
    H11=1+delta
    H22=approx2+delta
    check(H11*H22>approx1**2,"dyadic curvature")
    sd=Counter()
    for a,b in product(range(-B,B+1),repeat=2):
        base=[a*a-1,-2*a*b,b*b]
        sign=K.sign(base)
        val=H11*a*a-2*approx1*a*b+H22*b*b-1
        check((val+eta/4<0)==(sign<0) and (val-eta/4<0)==(sign<=0),"dyadic boundary")
        sd[sign]+=1
    return dict(box=B,eta=str(eta),delta=str(delta),a1=str(approx1),a2=str(approx2),
                sign_counts=[sd[s] for s in (-1,0,1)])


@lru_cache(maxsize=1)
def real_data():
    examples=[(1,[x],-x,0),(2,[],x*x+y*y,1),(2,[x,y],x*y*y+y,0),
              (1,[x,-x-1],x,0)]
    labels=[real_recession(*args) for args in examples]
    check(labels==["negative real escape","bounded real sublevel",
          "bounded below with unbounded real sublevel","bounded real sublevel"],"real recession")
    b=real_box(*examples[1])
    check(b==2 and not exterior(*examples[1],b),"real box")
    return dict(labels=labels,box=b)


def parameters():
    vals=[[Q(1,d)] for d in [4,5,7,13,25,26,27,30,64,97,131]]
    return vals+[[-Q(19,20),Q(19,20)],[-Q(9,10),Q(9,10)]]


@lru_cache(maxsize=1)
def planar_navigation():
    return dict(windows=odd_window_tests(), pencils=pencil_tests(), ellipse=whole_fixtures(),
                reduced_bases=one_scale_exact_fixtures(), line_clips=clip_fixtures(),
                tangency=tangency_checks(), separation=stieltjes_tests(),
                boundaries=boundary_tests(), blocks=navigation_tests(), grammar=check_pattern_fixture())


@lru_cache(maxsize=1)
def rank_six_data():
    return dict(split_centroid=check_split_centroid(),
                synchronized_perturbations=check_sync_perturbations(),
                quadratic_transport=check_nonsync_quadratic(),
                perturbations=check_sextic_perturbations(),
                arbitrary_sextic=check_arbitrary_sextic(), centroid=check_centroid(),
                septic_contact=check_degree_seven(),
                sextic=sextic_norm_checks(), shared_field=run_many_clock_checks(), curvature=curvature_slice_checks(),
                flags=verify_flag_cover(), fibers=rank_fiber_checks(),
                coupled_norms=two_clock_checks(), septic_cover=septic_cover_fixture(),
                reducible_level=reducible_level_checks())


def make():
    K=Field(*CUBIC)
    params=parameters()
    cases=[dict(beta=[str(a) for a in b],record=generate(K,[0,1],b)) for b in params]
    return dict(version=5,rank_six=copy.deepcopy(rank_six_data()),navigation=copy.deepcopy(planar_navigation()),trace=trace_data(),bridges=bridge_data(),
                threshold=threshold_data(),residual=cases,rounding=rounding_data(),real=copy.deepcopy(real_data()))


def validate(data):
    check(set(data)=={"version","trace","bridges","threshold","residual","rounding","real","navigation","rank_six"} and data["version"]==5,
          "certificate schema")
    check(data["rank_six"]==rank_six_data(),"rank-six certificate")
    check(data["navigation"]==planar_navigation(),"Farey navigation certificate")
    replay(data["trace"])
    K=Field(*CUBIC)
    check(data["real"]==real_data(),"real diagnostic")
    check(data["rounding"]==rounding_data(),"rounding certificate")
    check([c["beta"] for c in data["residual"]]==[[str(a) for a in b] for b in parameters()],
          "residual parameter suite")
    for case in data["residual"]:
        verify_pair(K,[0,1],list(map(Q,case["beta"])),case["record"])
    check(data["bridges"]==bridge_data(),"bridge certificate")
    t=data["threshold"]
    box_check(2,[],x*x+y*y,1,t["box"]["B"],t["box"]["proofs"])
    check(t==threshold_data(),"threshold certificate")


def reject(fn):
    try:
        fn()
    except (ValueError,ArithmeticError,IndexError,KeyError,TypeError):
        return
    raise AssertionError("invalid case accepted")


def corruptions(data):
    cases=[]
    def change(path,value):
        obj=copy.deepcopy(data)
        target=obj
        for k in path[:-1]:
            target=target[k]
        target[path[-1]]=value
        # Re-encode first so rejection cannot rely on an old digest.
        cases.append(lambda obj=obj:validate(json.loads(encode(obj))))
    change(["trace","embeddings","cubic",2],["0","-1"])
    change(["trace","steps",1,"center"],[poly(0).data()])
    change(["trace","steps",1,"squares",0,0],["-1"])
    change(["trace","steps",2,"map"],[x.data()])
    change(["trace","steps",6,"point"],["1","1"])
    change(["trace","steps",6,"relation"],"<")
    change(["trace","steps",8,"gates",0,1],"0")
    change(["trace","ledger",7,5],0)
    change(["residual",0,"record","pair",0,0],2)
    change(["residual",1,"record","residues",0],0)
    change(["residual",2,"record","strict"],not data["residual"][2]["record"]["strict"])
    change(["threshold","box","proofs",0,0,1],"-1/3")
    change(["threshold","norm","yes",0,"period"],1+data["threshold"]["norm"]["yes"][0]["period"])
    change(["threshold","split","cosets"],[[0,0]])
    change(["bridges","tensor","pure"],136)
    change(["bridges","fields","common_degree"],3**11)
    change(["threshold","norm","cover",0,0],[4])
    change(["real","labels",0],"bounded real sublevel")
    change(["rounding","sign_counts"],[0,0,81])
    change(["navigation","blocks","synthetic_run"],2047)
    change(["navigation","grammar","inferred","e"],7)
    change(["navigation","grammar","order42813",1,0],42813)
    change(["rank_six","flags","five_ray_minimum"],2)
    change(["rank_six","flags","parabola_has_cover"],True)
    change(["rank_six","fibers","nonnative_double_contacts"],0)
    change(["rank_six","fibers","interior_ties"],0)
    change(["rank_six","coupled_norms","open_wall_return",0],24)
    change(["rank_six","coupled_norms","interior_crossing",2,0],72)
    change(["rank_six","septic_cover","complete_native_points",0,2],0)
    change(["rank_six","septic_cover","bezout_numerator_coefficients",0,0],"257")
    change(["rank_six","septic_cover","upstairs_degrees"],[14])
    change(["navigation","boundaries",4,2],[False,True])
    change(["rank_six","coupled_norms","separated_walls","strict_height_wall_feasible"],True)
    change(["rank_six","coupled_norms","separated_walls","upper_exponents"],[4,0])
    change(["rank_six","reducible_level","native_minimum"],-8)
    change(["rank_six","reducible_level","native_minimizer",5],0)
    change(['navigation', 'tangency', 'mordell_constant'],16)
    change(['navigation', 'tangency', 'real_extension_tangency'],[5, 3])
    change(['navigation', 'separation', 'prime_rank'],7)
    change(['navigation', 'reduced_bases'],0)
    change(['navigation', 'line_clips'],8)
    change(['rank_six', 'sextic', 'seed_count'],2)
    change(['rank_six', 'sextic', 'perturbed_nonzero_exponents'],[0])
    change(['rank_six', 'curvature', 'determinant_points'],728)
    change(['rank_six', 'shared_field'],4611)
    change(['navigation', 'tangency', 'boundary_degrees'],[3, 6])
    change(['navigation', 'pencils', 'no'],0)
    change(['navigation', 'windows', 'strip_cases'],1)
    change(['navigation', 'ellipse'],{})
    change(['rank_six', 'septic_contact', 'minors'],4)
    change(['rank_six', 'arbitrary_sextic', 'periods', 0],155)
    change(['rank_six', 'centroid', 'rejected_split_field'],False)
    change(['rank_six', 'perturbations', 'scaled_shared_wall', 0],8)
    change(['rank_six', 'perturbations', 'quadratic_models', 'double', 'mixed_coefficient'],192)
    change(['rank_six', 'quadratic_transport', 'compatible_sign_masks'],64)
    change(['rank_six', 'synchronized_perturbations', 'zero_plane', 'box_points'],12375)
    change(['rank_six', 'synchronized_perturbations', 'synchronized_double', 'native_trace_row', 4],3)
    change(['rank_six', 'split_centroid', 'projector_dimensions', 0],2)
    change(["residual"],[])
    change(["threshold","spectral","tail_signs"],[1,0,1,1])
    cases.extend([lambda:spectral_return(Field(*CUBIC),[[2]],[0],[1],[{((3,),0):(1,)}],[x],1,{(0,)}),
                  lambda:Field([-2,0,1],[1,2]).embedding(Field([-2,0,1],[1,2]),[0,-1]),
                  lambda:list(split_cosets(2,[x+y-1,x,y],x*x+y*y,eye(2),1)),
                  lambda:list(sections(2,[x,y],x*y*y+y,[1,0])),
                  lambda:Field([1,0,-2,0,1],[-2,0]),
                  lambda:trace_field(Field(*CUBIC),[["rat","0"],["div",0,0,["1"]]]),
                  lambda:verify_domain(2,[x,y,x+y-1],[x,y]),
                  lambda:refute(2,[poly(1)],[[[0],"1",poly(1).data()]])])
    for fn in cases:
        reject(fn)
    return len(cases)


def additional():
    # Strict vs exact dense fiber, and a circuit margin with a separately priced point.
    K=Field(*CUBIC)
    check(integer_zero_fiber(K,2,[x-z*y-Q(1,2)],[]) is None,"inhomogeneous ghost zero")
    check(integer_zero_fiber(K,2,[x-z*y],[])==(0,0),"homogeneous zero")
    check(integer_zero_fiber(K,2,[x-y], [x-3])==(3,3),"rational fiber clipping")
    for q in range(-6,7):
        for p in range(-8,9):
            check(K.sign([Q(p)-Q(1,2),-q])!=0,"dense fiber unexpectedly attained")
    check((Q(1,2)**(2**10)).denominator.bit_length()==1025,"circuit separation")
    # Every |x|<=0 wall has an inexpensive complete discovery certificate.
    B,proof=discover_box(1,[x,-x],poly(0),0)
    check(bounded_point(1,[x,-x],poly(0),0,B,proof)==(0,),"box discovery")
    for c in range(-2,3):
        check(decide(["forall","exists"],lambda s:s(y*y-x*x-c)==0)==(c>=0),
              "quantifier alternation")
    for a,b,c,d in product(range(-2,3),repeat=4):
        mat=[[a,b],[c,d]]
        U,S,V=smith(mat)
        check(mm(mm(U,mat),V)==S and S[0][1]==S[1][0]==0 and
              (not S[1][1] or S[1][1]%S[0][0]==0),"Smith invariants")
        check(all(v.denominator==1 for T in (U,V) for row in inverse(T) for v in row),
              "Smith basis not unimodular")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trace",type=Path)
    parser.add_argument("--certificate",type=Path)
    parser.add_argument("--costs",action="store_true",help="report per-node costs of a trace")
    parser.add_argument("--emit",type=Path,help="write regenerated canonical certificate here")
    opts=parser.parse_args()
    if opts.trace or opts.costs:
        doc=json.loads(opts.trace.read_text()) if opts.trace else trace_data()
        print(json.dumps(replay(doc,costs=opts.costs),indent=2));return
    if opts.certificate:
        validate(json.loads(opts.certificate.read_text()));print("certificate verified");return
    data=make()
    validate(data)
    if opts.emit:
        opts.emit.write_bytes(encode(data));return
    manifest=json.loads((HERE/"SHA256.json").read_text())
    expected={"README.md","PROOF-AUDIT.md","Typed-Observation-and-Stationary-Returns.tex",
              "Typed-Observation-and-Stationary-Returns.pdf","certificate.json",
              "verify_release.py","frames.py","residual.py","thresholds.py","exact.py",
              "algebra.py","observation.py","real_signs.py","farey_navigation.py","farey_patterns.py","flag_cover.py","rank_six_fibers.py",
              "coupled_norms.py","curve_return.py","cubic_tangency.py","radical_separation.py","one_cap_basis.py","ellipse_line_clips.py","sextic_norm_returns.py","same_field_returns.py","finite_curvature.py","odd_modular_windows.py","hessian_pencils.py","rational_ellipse.py","degree_seven.py","arbitrary_sextic.py","norm_centroid.py","sextic_perturbations.py","sextic_quadratic_transport.py","synchronized_perturbations.py","split_centroid.py","reducible_levels.py"}
    check(set(manifest)==expected,"manifest entries")
    for name,digest in manifest.items():
        check(sha256((HERE/name).read_bytes()).hexdigest()==digest,"SHA256 mismatch: "+name)
    check(encode(data)==(HERE/"certificate.json").read_bytes(),"certificate regeneration")
    n=corruptions(data)
    additional()
    print(f"Verified {len(expected)} SHA256 entries, canonical certificate, "
          f"{len(data['residual'])} exact residuals, 625 Smith matrices and {n} semantic corruptions.")


if __name__=="__main__":
    main()
