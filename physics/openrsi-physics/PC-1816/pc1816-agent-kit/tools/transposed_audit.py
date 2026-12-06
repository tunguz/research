#!/usr/bin/env python3
"""Search subsets of private words directly, pruning with exact Hermitian tests."""
import argparse
from itertools import combinations, product
import json
from pathlib import Path
from time import monotonic
from crosscheck_projective import ZERO, ONE, conj, mul, observed_geometry, orthogonal, perpendicular, ray_id


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def hermitian(q):
    require(len(q)==9 and all(type(v) is int for v in q), "invalid certificate coefficients")
    require(sum(q[:3])<0, "nonnegative trace")
    h = [[ZERO]*3 for i in range(3)]
    for i in range(3):
        h[i][i]=(q[i],0)
    for k,(i,j) in enumerate(combinations(range(3),2)):
        x,y=q[3+2*k:5+2*k]
        h[i][j]=(x+y,2*y)
        h[j][i]=conj(h[i][j])
    return h


def form(h,u,v):
    return tuple(map(sum,zip(*(mul(mul(conj(a),h[i][j]),b)
                               for i,a in enumerate(u) for j,b in enumerate(v)))))


def plane_span(a):
    axes=[tuple(ONE if i==j else ZERO for i in range(3)) for j in range(3)]
    u=next(v for v in (perpendicular(a,e) for e in axes) if any(z!=ZERO for z in v))
    v=perpendicular(a,u)
    require(orthogonal(u,v) and orthogonal(v,a) and orthogonal(u,a)
            and any(z!=ZERO for z in v), "invalid spanning pair")
    return u,v


def accepts(h,span):
    u=span[0]
    uu,imag=form(h,u,u)
    require(imag==0,"failed Hermitian diagonal")
    if uu<0 or len(span)==1:
        return uu>=0
    v=span[1]
    vv,imag=form(h,v,v)
    require(imag==0,"failed Hermitian diagonal")
    x,y=form(h,u,v)
    return vv>=0 and uu*vv>=x*x-x*y+y*y


def main(control, certificates):
    start=monotonic()
    alice,bob=observed_geometry(control)
    words=list(product(*alice))
    def hit(v,w):
        return any(orthogonal(v,a) for a in w)
    def excludes(base,w):
        return all(hit(v,w) for v in base)
    owners=[[j for j,base in enumerate(bob) if excludes(base,w)] for w in words]
    require(len(owners)==243 and all(owners), "invalid reference cover")
    private=[w for w,owner in zip(words,owners) if len(owner)==1]
    require(len(private)==72, "unexpected private-word count")
    alice_rays=sum(alice,[])
    special={}
    for a,b in combinations(alice_rays,2):
        v=perpendicular(a,b)
        special[ray_id(v)]=v
    require(len(special)==69,"unexpected pair-orthogonal directions")
    lines=list(special.values())
    spans=[(v,) for v in lines]+[plane_span(a) for a in alice_rays]
    # Which of the 84 cone types may supply an effect that excludes each word?
    can_hit=[sum(1<<i for i,v in enumerate(lines) if hit(v,w)) |
             sum(1<<(len(lines)+i) for i,a in enumerate(alice_rays) if a in w)
             for w in private]
    coeff=json.loads(certificates.read_text())
    require(isinstance(coeff,list) and len(coeff)>0,"empty certificate")
    bad=[0]*len(spans)
    for j,row in enumerate(coeff):
        h=hermitian(row)
        for i,span in enumerate(spans):
            if not accepts(h,span):
                bad[i]|=1<<j
    # A measurement summing to I must allow a negative direction for each
    # supplied negative-trace form. Precompute the union by each byte of types.
    all_forms=(1<<len(coeff))-1
    lookup=[]
    for first in range(0,len(spans),8):
        row=[0]
        for bit in bad[first:first+8]:
            row += [x|bit for x in row]
        lookup.append(row)
    def can_resolve_identity(types):
        fails=0
        for row in lookup:
            fails |= row[types&255]
            if fails==all_forms:
                return True
            types >>= 8
        return False
    # A state is the common allowed cone types of a subset of the words processed
    # so far. Include or skip the next word. Once separated, every future
    # subset extension is separated too. Identical retained states have the
    # same closure, i.e. exactly the words accepting all their common types.
    states={(1<<len(spans))-1}
    for w in can_hit:
        new={s&w for s in states}
        for s in new.difference(states):
            if can_resolve_identity(s):
                if sum((s&mask)==s for mask in can_hit)>=9:
                    raise ValueError("the supplied certificate leaves nine private words unseparated")
                states.add(s)
    histogram={}
    for s in states:
        covered=sum((s&w)==s for w in can_hit)
        histogram[covered]=histogram.get(covered,0)+1
    require(max(histogram)<=8,"the separators leave a candidate with nine or more words")
    print(json.dumps({"private_words":72,"cone_types":len(spans),"matrices":len(coeff),
                      "unseparated_type_intersections":len(states),
                      "closure_size_histogram":dict(sorted(histogram.items())),
                      "max_private_words_per_Bob_POVM":max(histogram),
                      "elapsed_seconds":round(monotonic()-start,3)},indent=2))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("control",type=Path)
    parser.add_argument("separators",type=Path)
    args=parser.parse_args()
    main(args.control,args.separators)
