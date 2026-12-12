#!/usr/bin/env python3
"""Check all H51(F3) pair cones and prove the maximum clique at I/3."""
import argparse
from collections import Counter
from functools import lru_cache
import gzip
from itertools import combinations
import json
from pathlib import Path
from f3_geometry import (COEFF, Z, all_columns, columns, conj, eligible, geometry, inner, mul,
                         num, one, orbits, outer, plus, scale, zero, target)
from f3_rank import check_prime, exact_span
from f3_clique import maximum_clique, degree_ordered_clique

FRESH_TARGET=(5680525749679264768,7104116538576629760,5662101785453656064,-16750988033267442,-20234664483011732,-7774973441592266,8327784371122718,-7714484270375451,23209915487381864)
HERE=Path(__file__).resolve().parent
def require(test,message):
    if not test:raise ValueError(message)

@lru_cache(None)
def plane_atom(point,j,d,a,b):
    p,q=geometry(point)[3][j]
    u,v=scale((num(d),zero),p),scale((num(a),num(b)),q)
    return outer(tuple(plus(x,y) for x,y in zip(u,v)))

def support_column(i,lines,planes,point):
    if isinstance(i,int):
        if i<153:
            require(i in lines,"ineligible line")
        else:
            require(i<153+18*len(COEFF) and (i-153)//len(COEFF) in planes,"ineligible plane sample")
        return columns(point)[i]
    j,d,a,b=i
    require(j in planes and all(type(k) is int for k in i) and d>0,"invalid custom plane ray")
    return plane_atom(point,j,d,a,b)

def solve_positive(cols,rhs=None):
    rhs=[1,1,1,0,0,0,0,0,0] if rhs is None else rhs
    k=len(cols)
    require(1<=k<=9,"support size")
    aug=[list(row)+[num(rhs[i])] for i,row in enumerate(zip(*cols))]
    for j in range(k):
        def distance(p):
            a=aug[p][j]
            return max(0,a.lo,-a.hi)
        p=max(range(j,9),key=distance)
        require(distance(p)>0,"uncertain primal column rank")
        aug[j],aug[p]=aug[p],aug[j]
        for r in range(j+1,9):
            factor=aug[r][j]/aug[j][j]
            for c in range(j+1,k+1):
                aug[r][c]=aug[r][c]-factor*aug[j][c]
    x=[zero]*k
    for r in reversed(range(k)):
        q=aug[r][k]
        for j in range(r+1,k):q=q-aug[r][j]*x[j]
        x[r]=q/aug[r][r]
    require(all(a.lo>0 for a in x),"nonpositive primal coefficient")

@lru_cache(None)
def primal(ids,point,rhs=None):
    cols=[]
    for i in ids:
        cols.append(columns(point)[i] if type(i) is int else plane_atom(point,*i))
    rhs=tuple(target(point)) if rhs is None else rhs
    solve_positive(cols,rhs)
    if len(ids)<9:
        require(exact_span(ids,point,rhs),"identity outside algebraic span")

def dual(h,lines,planes,point,rhs=None):
    rhs=target(point) if rhs is None else rhs
    require(type(h) is list and len(h)==9 and all(type(x) is int for x in h) and sum(x*y for x,y in zip(h,rhs))<0,"dual trace")
    for i in lines:
        val=sum((a.lo*x if x>=0 else a.hi*x) for x,a in zip(h,columns(point)[i]))
        require(val>=0,"dual fails on line")
    H=[[Z for j in range(3)] for i in range(3)]
    for i in range(3):H[i][i]=(num(2*h[i]),zero)
    for k,(i,j) in enumerate(combinations(range(3),2)):
        H[i][j]=(num(h[3+2*k]),num(h[4+2*k]))
        H[j][i]=conj(H[i][j])
    def Hv(v):
        return tuple(plus(plus(mul(row[0],v[0]),mul(row[1],v[1])),mul(row[2],v[2])) for row in H)
    for j in planes:
        u,v=geometry(point)[3][j]
        hu,hv=Hv(u),Hv(v)
        x=inner(u,hu)[0];y=inner(v,hv)[0]
        a,b=inner(u,hv)
        require(x.lo>=0 and y.lo>=0 and (x*y-a*a-b*b).lo>=0,"dual fails on shared plane")

def controls(point):
    from fresh_trace import required_pairs
    def reject(reason,func):
        try:func()
        except ValueError as exc:
            require(str(exc)==reason,f"unexpected control rejection: {exc}")
        else:raise ValueError(f"control escaped: {reason}")
    reject("ineligible line",lambda:support_column(0,[],[],point))
    reject("dual fails on line",lambda:dual([-1,-1,-1,0,0,0,0,0,0],[0],[],point))
    require(not exact_span((0,),point,tuple(target(point))),"false small-support span accepted")
    reject("guide contains a larger clique",lambda:required_pairs([6,5,3],2))
    return 4

def main():
    par=argparse.ArgumentParser(description=__doc__)
    par.add_argument("--self-test",action="store_true",help="also exercise four negative controls")
    par.add_argument("--point", choices=("F3","H0"), default="F3")
    par.add_argument("--certificate",type=Path)
    args=par.parse_args()
    check_prime()
    point=args.point
    path=args.certificate or HERE/(point.lower()+"_pairs.json.gz")
    raw=json.loads(gzip.decompress(path.read_bytes()))
    rec={(a,b):(kind,cert) for a,b,kind,cert in raw}
    require(len(rec)==len(raw),"orbit count")
    adj=[0]*729; unknown=[0]*729; used=set();counts=Counter()
    for p,orb in orbits(point):
        kind,cert=rec[p];used.add(p)
        lines,planes=eligible(*p,point)
        if kind in ('p','b'):
            for j in cert:support_column(j,lines,planes,point)
            ids=tuple(tuple(j) if type(j) is list else j for j in cert)
            require(len(set(ids))==len(ids),"duplicate primal column")
            primal(ids,point)
        elif kind=='d':
            dual(cert,lines,planes,point)
            for a,b in orb:
                require(a!=b,"nonviable single word")
                adj[a]|=1<<b;adj[b]|=1<<a
        elif kind=="?" and point=="H0":
            for a,b in orb:
                require(a!=b,"unresolved single word")
                unknown[a]|=1<<b;unknown[b]|=1<<a
        else:raise ValueError("unclassified pair")
        counts[kind]+=len(orb)
    require(used==set(rec) and sum(counts.values())==729*730//2,"pair orbit partition")
    solver=maximum_clique if point=="F3" else degree_ordered_clique
    clique,nodes=solver(adj)
    upper_nodes=nodes
    if counts["?"]:
        upper,upper_nodes=solver([x|y for x,y in zip(adj,unknown)])
        require(len(upper)==len(clique),"clique upper and lower bounds differ")
    require(len(clique)=={"F3":15,"H0":34}[point] and all(adj[a]>>b&1 for a,b in combinations(clique,2)),"maximum clique")
    print(json.dumps(dict(point=point,negative_controls=controls(point) if args.self_test else 0,weights=target(point)[:3],words=729,pair_orbits=len(used),viable_words=729,unordered_incompatible_pairs=counts['d'],
        positive_pairs_including_diagonals=counts['p']+counts['b'],unknown_pairs=counts['?'],maximum_clique=len(clique),
        clique_word_indices=clique,color_bound_nodes=nodes,upper_color_bound_nodes=upper_nodes),indent=2))

if __name__=='__main__':
    main()
