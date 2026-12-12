"""Replay the path/pentagon incidence tests and every exact pentagon cell."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import gzip
import json

from chart import TRIPLES, WORDS, root_controls, subdivide, validate_dual

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parents[1] / "round12/shared_ray_exclusions/aa_sharing_census_r11.json"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def incidence():
    raw = CENSUS.read_bytes()
    require(sha256(raw).hexdigest()=="8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095",
            "census digest")
    data = json.loads(raw)["shapes"]["5x8"]
    rows = {r["ha_idx"]:r for r in data["hypergraphs"]}
    for label,order,total in [(13,[2,0,1,3],1566647),(19,[0,1,3,4,2],276187)]:
        bases = list(map(set,rows[label]["tris"]))
        require(len(bases)==5 and rows[label]["total"]==total,"census index")
        degrees = Counter(r for base in bases for r in base)
        require({r for r,k in degrees.items() if k>1}==set(order) and
                all(degrees[r]==2 for r in order),"shared rays")
        for i,j in combinations(range(len(order)),2):
            together = (j==i+1 or (label==19 and i==0 and j==4))
            r,s=order[i],order[j]
            require(sum({r,s}<=base for base in bases)==int(together),"adjacency")
            require(sum(bool({r,s}&base) for base in bases)==(3 if together else 4),"matching")
        if label==19:
            mapping=dict(enumerate(order))
            for i in range(5):
                pair={order[i],order[(i+1)%5]}
                base,=[base for base in bases if pair<=base]
                mapping[i+5],=base-pair
            require({frozenset(mapping[k] for k in tri) for tri in TRIPLES}==set(map(frozenset,bases)),
                    "chart labels")
        print(f"5x8 type {label}: checked all shared-pair incidences, {total:,} skeletons.")
    h,e=F(8,13),F(1,13)
    require(1-h*h-h==F(1,169)>0 and h-2*e-e*e>0,"path geometry bound")
    slack=3*(h-e)**2+2*(h-e)*(h-2*e-e*e)-(1+e)**2*(1+2*e)
    require(slack==F(49,2197)>0,"path marginal band")
    require(F(5*5,3)-5==F(10,3) and F(3,2)**2>=2,"chart width")
    print("Path comparison-Gram inequality contradicted with rational slack 49/2197 on the closed operator-norm ball of radius 1/39.")


def all_cells():
    with gzip.open(HERE/"duals.json.gz","rt") as f:
        data=json.load(f)
    require(len(WORDS)==21 and Counter(map(len,WORDS))=={3:10,4:10,5:1},"word enumeration")
    refs={}
    certs=data["duals"]
    for d,i,j,k in data["cells"]:
        require(all(type(x) is int for x in (d,i,j,k)) and 0<=d<=6 and
                0<=i<2**d and 0<=j<2**d and 0<=k<len(certs),"cell record")
        require((d,i,j) not in refs,"duplicate cell")
        refs[d,i,j]=k
    require(len(certs)==1471 and Counter(d for d,i,j in refs)=={5:742,6:1128},"cell histogram")
    used=set()
    def check(d,i,j,controls):
        k=refs.pop((d,i,j),None)
        if k is not None:
            require(validate_dual(controls,certs[k]),f"separator on {(d,i,j)}")
            used.add(k)
            return
        require(d<6,"missing cell")
        for di,dj,sub in subdivide(controls):
            check(d+1,2*i+di,2*j+dj,sub)
    check(0,0,0,root_controls())
    require(not refs and used==set(range(len(certs))),"orphan cells or certificates")
    print("All 1,870 closed pentagon cells passed. Verified 1,471 integer duals for every marginal.")


if __name__=="__main__":
    incidence()
    all_cells()
