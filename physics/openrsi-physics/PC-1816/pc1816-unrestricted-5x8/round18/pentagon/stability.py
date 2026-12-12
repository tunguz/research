"""Prove a uniform all-state neighbourhood by shifting the pencil at each ray."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import gzip
import json

from chart import TRIPLES, WORDS, adj, positive_on_box, root_controls, subdivide, symmetric_coefficients


HERE = Path(__file__).resolve().parent
DENOMINATOR = 30000
MAX_DEPTH = 12


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def diameter_bound(matrix):
    a,b,c,d,e,f = matrix
    radii = (abs(b)+abs(c), abs(b)+abs(e), abs(c)+abs(e))
    diag = (a,d,f)
    return max(v+r for v,r in zip(diag,radii)) - min(v-r for v,r in zip(diag,radii))


def shrink(matrix):
    # Multiply by the tube denominator before subtracting the diameter times I.
    delta = diameter_bound(matrix)
    a,b,c,d,e,f = [v*DENOMINATOR for v in matrix]
    return symmetric_coefficients((a-delta,b,c,d-delta,e,f-delta))


def forms(dual):
    require(len(dual)==len(WORDS) and
            all(len(row)==6 and all(type(i) is int for i in row) for row in dual), "matrix schema")
    a,b,c,d,e,f = map(sum,zip(*dual))
    require(a<0 and a*d>b*b and a*(d*f-e*e)-b*(b*f-c*e)+c*(b*e-c*d)<0,
            "dual sum must be negative definite")
    out=[]
    for word, row in zip(WORDS,dual):
        a,b,c,d,e,f = row
        trace = shrink((d+f,-b,-c,a+f,-e,a+d))
        determinant = shrink(adj(row))
        for r in word:
            out.append((r,trace,determinant))
    return out


def five_slots():
    witnesses = {}
    for word in product(*TRIPLES):
        witnesses.setdefault(tuple(sorted(set(word))), word)
    require(len(WORDS)==21 and all(w in witnesses for w in WORDS), "five-slot lifts")
    for w in WORDS:
        s = witnesses[w]
        require(all(r in tri for r,tri in zip(s,TRIPLES)) and set(s)==set(w), "wrong selected rays")


def main():
    five_slots()
    blob = (HERE/"duals.json.gz").read_bytes()
    require(sha256(blob).hexdigest()=="a8b252e961931e0ea266d688f442a38d8ebdf97e4f661097ee4cf778b6e32816", "pentagon certificate archive")
    data = json.loads(gzip.decompress(blob))
    forms_by_id = [forms(cert) for cert in data["duals"]]
    owners = {(d,i,j):n for d,i,j,n in data["cells"]}
    require(len(owners)==len(data["cells"])==1870, "input partition")
    # All centers have integral coordinates in units of 1/2^(MAX_DEPTH+1).
    def center(d,i,j):
        scale = 2**(MAX_DEPTH-d)
        return ((2*i+1)*scale, (2*j+1)*scale)
    centers = [(*center(d,i,j),n) for (d,i,j),n in owners.items()]
    depths = Counter()

    def fits(controls,n):
        return all(positive_on_box(t,controls[r]) and positive_on_box(q,controls[r])
                   for r,t,q in forms_by_id[n])

    def certify(d,i,j,controls,owner):
        if owner is None:
            owner = owners.pop((d,i,j),None)
            if owner is None:
                require(d<6, "hole in frozen partition")
        if owner is not None:
            if fits(controls,owner):
                depths[d]+=1
                return
            x,y = center(d,i,j)
            neighbors = sorted(centers, key=lambda c:(c[0]-x)**2+(c[1]-y)**2)[:50]
            for n in dict.fromkeys(v[2] for v in neighbors):
                if n != owner and fits(controls,n):
                    depths[d]+=1
                    return
            require(d<MAX_DEPTH, f"uncovered cell {(d,i,j)}")
        for di,dj,sub in subdivide(controls):
            certify(d+1,2*i+di,2*j+dj,sub,owner)

    certify(0,0,0,root_controls(),None)
    require(not owners, "unreached initial cells")
    require(sum(n*4**(MAX_DEPTH-d) for d,n in depths.items())==4**MAX_DEPTH,
            "incomplete area")
    require(depths == {5:728, 6:1168, 7:52, 8:42, 9:21, 10:12}, "tube partition counts")
    print(f"Pentagon all-state closed projector tube 1/{DENOMINATOR}: "
          f"{sum(depths.values())} cells; depths {dict(sorted(depths.items()))}.")


if __name__=="__main__":
    main()
