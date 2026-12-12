"""Uniform word-measure bounds from finite small graphs. No solver."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement,product
from math import comb


def require(ok,msg):
    if not ok:
        raise ValueError(msg)


def grow(family):
    out=set()
    for g in family:
        n=len(set().union(*g))
        for i,j in combinations(range(n+2),2):
            # In order of first appearance the new labels are n and n+1.
            if j==n+1 and i!=n:
                continue
            if (i,j) not in g:
                out.add(tuple(sorted(g+((i,j),))))
    return out


def spectrum(edges):
    # Every minimal cover is the union of one endpoint chosen per edge.
    choices={frozenset(x) for x in product(*edges)}
    return tuple(sorted(len(s) for s in choices if not any(u<s for u in choices)))


# Allowance polynomial in 1/s3, starting at the constant term.
RULES={(3,2):(3,), (4,3):(2,1), (4,2):(2,),
       (5,4):(2,0,1), (5,3):(1,2), (5,2):(0,4)}
STATS={(3,2):(14,3), (4,3):(108,8), (4,2):(72,6),
       (5,4):(932,16), (5,3):(878,14), (5,2):(433,9)}


def five_check(edges,v):
    """The two exceptions to 4/u from minimal cover sizes alone."""
    vertices=set().union(*edges)
    if v==(3,)*5:
        require(len(vertices)==5,"expected pentagon")
        hits=[S for k in range(6) for S in map(set,combinations(vertices,k))
              if all(S.intersection(e) for e in edges)]
        triples=[S for S in hits if len(S)==3]
        require(Counter(map(len,hits))=={3:5,4:5,5:1} and
                all(any(set(z)<=S for S in triples) for z in combinations(vertices,2)),
                "wrong pentagon covers")
    elif v==(3,3,3,3,4):
        path=[next(x for x in vertices if sum(x in e for e in edges)==1)]
        for _ in range(5):
            tail,=[x for e in edges if path[-1] in e for x in e if x not in path]
            path.append(tail)
        require(len(vertices)==len(path)==6,"expected six-vertex path")
        for C in ((1,3,4),(1,2,4),(0,2,3,5)):
            S={path[i] for i in C}
            require(all(S.intersection(e) for e in edges) and
                    all(any(S.intersection(e)=={x} for e in edges) for x in S),
                    "wrong path covers")


def verify_graphs():
    graphs={()}
    for q in range(1,6):
        graphs=grow(graphs)
        if q<3:
            continue
        reps={g:(max(Counter(x for e in g for x in e).values()),spectrum(g))
              for g in graphs if not set(g[0]).intersection(*g)}
        for (k,d),cap in RULES.items():
            if q!=k:
                continue
            cases=[v for deg,v in reps.values() if deg<=d]
            require((len(cases),len(set(cases)))==STATS[k,d],"graph family changed")
            if (q,d)==(5,2):
                for g,(deg,v) in reps.items():
                    if deg<=2:
                        five_check(g,v)
            a=3
            for v in set(cases):
                if (q,d)==(5,2) and v in ((3,)*5,(3,3,3,3,4)):
                    continue  # handled for every presentation by five_check
                # Multiply (allowance - bound) by s3^(q-2), then
                # expand at s3=a+u. Coefficients must all be nonnegative.
                coeff=[(cap[j] if j<len(cap) else 0)-v.count(j+2) for j in range(q-1)]
                shift=[sum(c*comb(q-2-j,t)*a**(q-2-j-t) for j,c in enumerate(coeff)
                           if q-2-j>=t) for t in range(q-1)]
                require(min(shift)>=0,"insufficient allowance")
                if len(cap)==1 and (not shift[0] if q==3 else not any(shift)):
                    require(v==(2,)*cap[0],"unexpected equality case")
            print("PASS q =",k,"degree <=",d,"families",STATS[k,d],"allowance",cap if (q,d)!=(5,2) else "path and cycle bound")


def excluded(a,b,local):
    """Assume globally independent triples on A, optionally local on B."""
    s,t,u=sorted(a)[:3]
    total=F(0)
    constant=True
    for count in b:
        q=min(count,5)
        d=2 if local else q-1
        cap=(0,5,-5,1) if (q,d)==(5,2) and u>=5 else RULES[q,d]
        total+=sum(F(c,u**j) for j,c in enumerate(cap))
        constant &= len(cap)==1 and (q==3 or u>3)
    return total<s*t or (constant and total==s*t)


def profile_census():
    for m,n in ((4,11),(5,8),(6,7)):
        pairs=list(product(*(combinations_with_replacement((3,4,5),k) for k in (m,n))))
        counts=[sum(fn(a,b) for a,b in pairs) for fn in (
            lambda a,b:excluded(a,b,False),
            lambda a,b:excluded(b,a,False),
            lambda a,b:excluded(a,b,True),
            lambda a,b:excluded(b,a,True),
            lambda a,b:excluded(a,b,True) or excluded(b,a,True))]
        expected={4:(1170,[26,521,141,851,851]),5:(945,[74,281,226,473,484]),
                  6:(1008,[135,206,282,368,425])}
        require((len(pairs),counts)==expected[m],"unexpected profile totals")
        print("PASS",(m,n),len(pairs),counts)


if __name__=="__main__":
    verify_graphs()
    profile_census()
