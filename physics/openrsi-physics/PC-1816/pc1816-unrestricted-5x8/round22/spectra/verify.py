"""Integer certificate for common marginal spectra at a perpendicular type-3 realization."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
BASES = ((0,2,3),(0,4,5),(1,6,7),(1,8,9),(10,11,12))
PAIRS = ((0,1),(0,2),(1,2))


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def add(a,b):
    return a[0]+b[0], a[1]+b[1]


def multiply(a,b):
    x,y=a
    u,v=b
    return x*u-y*v, x*v+y*u


def conj(z):
    return z[0],-z[1]


def norm(z):
    return z[0]*z[0]+z[1]*z[1]


def inner(a,b):
    terms=[multiply(conj(x),y) for x,y in zip(a,b)]
    return tuple(sum(xs) for xs in zip(*terms))


def normal(a,b):
    result=[]
    for j,k in ((1,2),(2,0),(0,1)):
        x,y=multiply(a[j],b[k])
        u,v=multiply(a[k],b[j])
        result.append((x-u,v-y))
    return result


def matrix_vector(matrix,v):
    return [inner([conj(z) for z in row],v) for row in matrix]


def projector(v):
    return [norm(z) for z in v]+[m for i,j in PAIRS for m in multiply(v[i],conj(v[j]))]


def word_weight(w):
    copies=tuple(sorted((w[:2].count(0),w[2:4].count(1))))
    return {(2,2):6,(0,2):2,(0,0):1}.get(copies,0)


def support_flats(rays):
    multiple=set()
    for i,j in combinations(range(len(rays)),2):
        v=normal(rays[i],rays[j])
        require(any(norm(z) for z in v),"coincident labels")
        multiple.add(tuple(k for k,r in enumerate(rays) if inner(r,v)==(0,0)))
    require({k for k in multiple if len(k)>2}=={(0,6,7,8,9),(1,2,3,4,5)},
            "wrong forced plane profile")
    neighbours={tuple(sorted((i,j))) for b in BASES for i,j in combinations(b,2)}|{(0,1)}
    require(neighbours=={(i,j) for i,j in combinations(range(13),2) if inner(rays[i],rays[j])==(0,0)},
            "wrong orthogonalities")
    return [(i,) for i in range(13)]+sorted(multiple)


def basis_on_perp(i,rays):
    b=next(row for row in BASES if i in row)
    return [rays[j] for j in b if j!=i]


def directions(k,rays):
    if len(k)>1:
        return [normal(rays[k[0]],rays[k[1]])]
    a,b=basis_on_perp(k[0],rays)
    return [a,b,[add(x,y) for x,y in zip(a,b)],
            [add(x,multiply((0,1),y)) for x,y in zip(a,b)]]


def primitive(row):
    scale=gcd(*row)
    return [v//scale for v in row] if scale else row


def pivots(rows):
    basis={}
    for row in rows:
        v=primitive(row)
        for i in sorted(basis):
            if v[i]:
                a=basis[i]
                v=primitive([a[i]*x-v[i]*y for x,y in zip(v,a)])
        if any(v):
            basis[next(i for i,x in enumerate(v) if x)]=v
    for j in sorted(basis,reverse=True):
        a=basis[j]
        for i in sorted(basis):
            if i>=j:
                break
            v=basis[i]
            if v[j]:
                basis[i]=primitive([a[j]*x-v[j]*y for x,y in zip(v,a)])
    return basis


def kernel(rows,n):
    basis=pivots(rows)
    den=lcm(*(abs(v[i]) for i,v in basis.items()))
    result=[]
    for j in sorted(set(range(n))-set(basis)):
        v=[0]*n
        v[j]=den
        for i,a in basis.items():
            v[i]=-a[j]*(den//a[i])
        result.append(primitive(v))
    return result


def candidate_spectra(rays,flats):
    data=json.loads((HERE/"candidates.json").read_text())
    words=list(product(*BASES))
    weights=[word_weight(w) for w in words]
    positive={i for i,w in enumerate(weights) if w}
    total=sum(weights)
    require(total==114,"word weight")
    hits=[{i for i in positive if set(k).intersection(words[i])} for k in flats]
    generators=[[projector(a) for a in directions(k,rays)] for k in flats]
    mask_words=[]
    constraints=[]
    actual=[]
    for mask in data["masks"]:
        selected=set(mask["words"])
        require(selected<=positive and sum(weights[i] for i in selected)>13,"light or invalid mask")
        patterns=[j for j,h in enumerate(hits) if selected<=h]
        require(set.intersection(positive,*(hits[j] for j in patterns))==selected,"unclosed mask")
        support=[v for i in patterns for v in generators[i]]
        actual.append([h[:3] for h in kernel(support,9)])
        env=mask["envelope"]
        normals=[]
        if env is not None:
            require(bool(env) and all(0<=j<len(flats) for j in env),"bad envelope")
            normals=kernel([v for i in env for v in generators[i]],9)
            require(all(sum(a*b for a,b in zip(h,v))==0 for h in normals for v in support),
                    "envelope omits a support direction")
        constraints.append([h[:3] for h in normals])
        mask_words.append(selected)
    spectra=set()
    precise=0
    closest=None
    for settings in data["tuples"]:
        require(0<len(settings)<=8 and all(0<=i<len(mask_words) for i in settings),"setting index")
        covered=set().union(*(mask_words[i] for i in settings))
        require(sum(weights[i] for i in covered)+(8-len(settings))*13>=total,"eight-setting weight budget")
        line=kernel([n for i in settings for n in constraints[i]],3)
        require(len(line)==1 and sum(line[0])!=0,"spectrum not fixed")
        s=tuple(Fraction(v,sum(line[0])) for v in line[0])
        require(min(s)>0 and len(set(s))==3 and s not in spectra,"candidate spectrum")
        spectra.add(s)
        if all(sum(a*b for a,b in zip(h,s))==0 for i in settings for h in actual[i]):
            precise+=1
        if closest is None or max(abs(v-Fraction(1,3)) for v in s)<closest[0]:
            closest=(max(abs(v-Fraction(1,3)) for v in s),s)
    require(len(spectra)==335,"candidate count")
    require(precise==0,"unenlarged span count")
    return precise,closest[1]


def hermitian(coeff):
    require(len(coeff)==6 and all(type(x) is int for x in coeff),"form entries")
    H=[[(0,0)]*3 for _ in range(3)]
    for (i,j),x,y in zip(PAIRS,coeff[::2],coeff[1::2]):
        H[i][j]=(x,y)
        H[j][i]=(x,-y)
    return H


def plane_positive(mat,a,b,rays):
    if a!=b:
        v=normal(rays[a],rays[b])
        return inner(v,matrix_vector(mat,v))[0]>0
    u,v=basis_on_perp(a,rays)
    mu,mv=matrix_vector(mat,u),matrix_vector(mat,v)
    diag=inner(u,mu)[0],inner(v,mv)[0]
    return min(diag)>0 and diag[0]*diag[1]>norm(inner(u,mv))


def check_clique(data,rays,flats):
    angle=5
    core={0,1,2,3,5,7,8,9,10}
    ten={0,1,2,3,4,7,8,9,10,11}
    generators=[[projector(v) for v in directions(k,rays)] for k in flats]
    unrestricted=0
    words=data["words"]
    require(len(words)==12 and len({tuple(w) for w in words})==12,"distinct witness words")
    require(all(len(w)==5 and all(a in b for a,b in zip(w,BASES)) for w in words),"invalid Alice word")
    pairs=list(combinations(range(len(words)),2))
    require(len(data["pair_forms"])==len(pairs),"incomplete clique")
    for (i,j),h in zip(pairs,data["pair_forms"]):
        left,right=words[i],words[j]
        allowed=[row for k,vs in zip(flats,generators) if set(k).intersection(left) and set(k).intersection(right) for row in vs]
        full=len(pivots(allowed))==9
        unrestricted+=full
        if {i,j}<=ten or {i,j}<=core:
            require(full,"linear span on the positivity subclique")
        den=114 if {i,j}<=core else 1052
        H=hermitian(h)
        M=max(sum(abs(x)+abs(y) for x,y in row) for row in H)
        require(M>0,"zero separator")
        mat=[[(den*x-(M if a==b else 0),den*y) for b,(x,y) in enumerate(row)] for a,row in enumerate(H)]
        for a,b in set(product(left,right)):
            if a!=b:
                sq=norm(inner(rays[a],rays[b]))
                length=inner(rays[a],rays[a])[0]*inner(rays[b],rays[b])[0]
                require(sq*angle**4 <= length*(angle**2-2)**2,"insufficient angle bound")
            require(plane_positive(mat,a,b,rays),"pair separator or margin")
    require(unrestricted==64,"unrestricted pairs")
    return len(pairs)


def positive_singletons(rays,closest):
    d=json.loads((HERE/"single.json").read_text())
    q=tuple(map(Fraction,d["spectrum"]))
    require(q==closest,"individual positive control at wrong spectrum")
    ws=d["words"]
    require(len(ws)==10 and len({tuple(w) for w in ws})==10 and
            all(len(w)==5 and all(i in b for i,b in zip(w,BASES)) for w in ws),"ten distinct words")
    require(len(d["decompositions"])==10 and len(d["pair_forms"])==45,"missing single-state certificates")
    den=lcm(*(x.denominator for x in q))
    target=[-int(x*den) for x in q]+[0]*6
    for w,vs in zip(ws,d["decompositions"]):
        require(len(vs)==9,"word decomposition size")
        for v in vs:
            require(len(v)==3 and all(len(z)==2 and all(type(x) is int for x in z) for z in v),"direction")
            require(any(inner(v,rays[i])==(0,0) for i in w),"direction misses the whole word")
        rows=[projector(v) for v in vs]+[target]
        solution=kernel(list(zip(*rows)),10)
        require(len(solution)==1,"word decomposition rank")
        coeff=solution[0]
        require(all(t*coeff[-1]>0 for t in coeff),"nonpositive decomposition")
        require(all(sum(a*b for a,b in zip(coeff,col))==0 for col in zip(*rows)),"word sum")
    for (left,right),coeff in zip(combinations(ws,2),d["pair_forms"]):
        require(len(coeff)==9 and all(type(x) is int for x in coeff),"single-state form")
        H=hermitian(coeff[3:])
        for i in range(3):
            H[i][i]=coeff[i],0
        require(sum(x*y for x,y in zip(q,coeff[:3]))<0,"word pair is not excluded at the candidate")
        require(all(plane_positive(H,i,j,rays) for i,j in product(left,right)),"single-state pair compression")
    print("At the listed spectrum closest to I/3, ten separate positive word decompositions pass; all 45 shared pairs fail.")


def main():
    data=json.loads((HERE/"example.json").read_text())
    rays=data["rays"]
    require(len(rays)==13 and all(len(v)==3 and all(len(z)==2 and all(type(a) is int for a in z) for z in v) for v in rays),"ray data")
    flats=support_flats(rays)
    precise,closest=candidate_spectra(rays,flats)
    print(f"335 positive simple spectra reconstructed. {precise} pass every original linear span in their selected heavy tuple.")
    print("Closest listed spectrum to I/3:",", ".join(map(str,closest)))
    positive_singletons(rays,closest)
    n=check_clique(data,rays,flats)
    print(f"{n} strict pair certificates give a lower bound of 12 settings for every spectrum in this flag.")


if __name__=="__main__":
    main()
