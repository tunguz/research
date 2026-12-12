"""Exact replay of exceptional search results. No SAT, SMT or SDP solver."""
from collections import Counter
from fractions import Fraction
from itertools import product,combinations
import gzip
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/"local"))
import moments
sys.path.insert(0,str(HERE.parent/"round45"))
from replay import check_gram,check_merge,check_support,tests,ranks,loss,require
from controls import fixtures


def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def check_geometry(rec,kind):
    m=rec["mask"]
    sides=(m["rows"],list(zip(*m["rows"])))
    counts=m["alice"],m["bob"]
    roots=rec["representatives"]
    aliases=any(len(set(r))!=len(r) for r in roots)
    heavy=False
    adj={}
    groups=[]
    for f,X in enumerate(sides):
        M=rec["gram"][f]
        G=loss.indices(counts[f])
        for i,h in enumerate(roots[f]):
            require(M[i]==M[h] and all(any(M[i][u]=="1" for u in g) for g in G),
                    "failure of alias/Gram equation")
        for g in G:
            if len(g)==3:
                for j,R in enumerate(sides[1-f]):
                    p=[v for v in g if R[v]=="1"]
                    if len(p)==1:
                        require("".join(X[p[0]])==rec["gram"][1-f][j],"axis implication")
            groups.append([(f,i) for i in g])
        for i in set(roots[f]):
            adj[f,i]={(1-f,j) for j in set(roots[1-f]) if X[i][j]=="0"}
            heavy |= len(adj[f,i])>=3
    require((aliases,heavy)=={"mixed":(True,True),"planes":(False,True),
                             "copies":(True,False)}[kind],"wrong exceptional stratum")
    keep={v for v in adj if len(adj[v])<=2}
    deficit=sum(max(0,3-sum(v in keep for v in g)) for g in groups)
    bad=0
    unseen=keep.copy()
    while unseen:
        comp=set()
        todo={next(iter(unseen))}
        while todo:
            v=todo.pop()
            comp.add(v)
            todo|=(adj[v]&keep)-comp
        unseen-=comp
        if all(len(adj[v]&keep)==2 for v in comp) and len(comp)%3==1:
            require(len(comp)>=10,"unexpected short cycle")
            bad+=1
    require(deficit+bad>=3,"sparse obstruction should give a classical response")
    return deficit


def verify():
    archive=read(HERE/"runs/hunt.json.gz")
    runs=archive["runs"]
    def lists(n):
        return [[3]*(n-i-j)+[4]*i+[5]*j for i,j in product((0,1),repeat=2)]
    expected=[([a,b],k) for m,n in ((4,11),(5,8),(6,7))
              for a,b,k in product(lists(m),lists(n),("planes","copies","mixed"))]
    require([(d["profile"],d["kind"]) for d in runs]==expected,"wrong schedule")
    require(Counter(d["status"] for d in runs)=={"target":122,"pending":10,"time":12},
            "wrong outcomes")
    require(sum(bool(d["records"]) for d in runs)==141,"sample count")
    outcomes=Counter()
    strata=Counter()
    keys=set()
    missing={}
    deficits=Counter()
    for k,d in enumerate(runs):
        ab=d["profile"]
        shape=tuple(map(len,ab))
        earlier=[]
        for j,r in enumerate(d["records"]):
            m=r["mask"]
            key=check_support(r,shape,5)
            require(key[:2]==tuple(map(tuple,ab)) and key not in keys,"wrong or repeated mask")
            keys.add(key)
            check_gram(r)
            deficits[check_geometry(r,d["kind"])]+=1
            flat="".join(m["rows"])
            require(all(any(flat[t]!=old[t] for t in bits) for old,bits in earlier),
                    "a learned conflict survived")
            tag,p=r["decision"],r["certificate"]
            if tag=="moment":
                pins=moments.verify(m,p)
            elif tag=="rank":
                ranks.verify(m,p)
                pins=range(len(flat))
            else:
                missing[k,j]=m
                if tag=="reduced":
                    pins=tests.verify(m,p)
                else:
                    require(tag=="pending" and p is None and d["status"]=="pending"
                            and j==len(d["records"])-1,"unexpected decision")
                    pins=set()
            require(len(pins)==r["pins"],"conflict width")
            earlier.append((flat,pins))
            outcomes[tag]+=1
            strata[shape[0],d["kind"]]+=1
    require(outcomes==dict(moment=1727,rank=1256,reduced=119,pending=10),"wrong totals")
    print("PASS",len(keys),"unique labelled masks, all filters and cuts",dict(outcomes))
    print("Sample counts by shape and stratum",dict(strata),"deficits",dict(deficits))
    extras=read(HERE/"runs/completion.json.gz")
    floors=[]
    kinds=Counter()
    for key,mode,*data in extras:
        m=missing.pop(tuple(key))
        if mode=="higher":
            moments.verify(m,data[0])
            kinds[mode]+=1
        else:
            require(mode=="merge","unexpected projection")
            typ,floor,proof=data
            check={"moment":loss.verify,"conditional":loss.verify_conditional}[typ]
            small=check_merge(m)
            value=check(small["alice"],small["bob"],loss.forbidden(small),proof)
            require(value>0 and str(value)==floor,"bad dual")
            floors.append(value)
            kinds[typ]+=1
    require(not missing and kinds==dict(higher=66,moment=12,conditional=51)
            and min(floors)==Fraction(615,131072),"unfinished secondary checks")
    print("PASS completion",dict(kinds),"minimum loss",min(floors))
    for name in ("sweep","extended"):
        for d in read(HERE.parent/"round45"/"runs"/(name+".json.gz"))["runs"]:
            for r in d["records"]:
                m=r["mask"]
                require(tuple(tuple(m[s]) for s in ("alice","bob","rows")) not in keys,
                        "duplicated a Round 45 sample")
    for name,m in fixtures():
        require(moments.discover(m,depth=5,rounds=5,strengthen=True) is None,
                "rejected physical control "+name)
    print("PASS physical controls and no labelled overlap with Round 45")


if __name__=="__main__":
    verify()
