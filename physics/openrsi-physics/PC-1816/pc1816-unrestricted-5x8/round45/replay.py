"""Standard-library replay of the Round 45 support and loss archives."""
from collections import Counter
from fractions import Fraction
from itertools import combinations,combinations_with_replacement,product
from pathlib import Path
import gzip
import json
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/"round44"))
from verify import check_support
from loss import indices,require
import phases,loss
import ranks
from compress import collapse
from transport import lift,violated
from local import filter as tests

SHAPES=((4,11),(5,8),(6,7))


def read(name):
    return json.loads(gzip.decompress((ROOT/"runs"/(name+".json.gz")).read_bytes()))


def profile(d):
    return tuple(map(tuple,d["profile"]))


def check_gram(record):
    m=record["mask"]
    R=m["rows"]
    for f in (0,1):
        X,Y=(m["bob"],m["alice"]) if f else (m["alice"],m["bob"])
        U=list(zip(*R)) if f else R
        M=record["gram"][f]
        reps=set(record["representatives"][f])
        require(len(M)==sum(X) and all(len(row)==sum(X) and set(row)<={"0","1"}
                and row[i]=="1" for i,row in enumerate(M)),"invalid Gram shape")
        for i,h in combinations(range(len(M)),2):
            require(M[i][h]==M[h][i],"asymmetric Gram flag")
            if i in reps and h in reps:
                require(sum(M[i][k]==M[h][k]=="0" for k in reps)<2,"Gram four-cycle")
            counts={sum(U[i][j]==U[h][j]=="1" for j in g) for g in indices(Y)}
            require((0 if M[i][h]=="1" else 1) not in counts,"Gram overlap mismatch")
        for g in indices(X):
            if len(g)>3:
                probes={sum((row[i]=="1")<<j for j,i in enumerate(g))
                        for row in list(zip(*U))+M}
                require(any(probes<=fam for fam in tests.families(len(g))),
                        "inconsistent Gram probes")


def check_merge(raw):
    small,maps=collapse(raw)
    # Verify the two local surjections separately, then recompute the OR
    # on every fibre. In particular all preimages of each scored zero vanish.
    for name,image in zip(("alice","bob"),maps):
        require(len(raw[name])==len(small[name]) and len(image)==sum(raw[name]),
                "incorrect merge dimension")
        for g,h in zip(indices(raw[name]),indices(small[name])):
            require({image[i] for i in g}==set(h),"cross-input merge")
    a,b=maps
    union=[["0"]*sum(small["bob"]) for _ in range(sum(small["alice"]))]
    for i,row in enumerate(raw["rows"]):
        for j,v in enumerate(row):
            if v=="1":
                union[a[i]][b[j]]="1"
    require(["".join(r) for r in union]==small["rows"],"wrong merged support")
    return small


def certificates(base,ext,keys):
    proofs=read("ranks")
    qutrit=set()
    for name,items in proofs.items():
        require(name in ("sweep","extended"),"unknown archive")
        for index,p in items.items():
            k,i=map(int,index.split("."))
            ref=(name,k,i)
            require(ref in keys and ref not in qutrit,"invalid phase reference")
            r=(base if name=="sweep" else ext)[k]["records"][i]
            ranks.verify(r["mask"],ranks.phase_record(r) if p=="reuse" else p)
            qutrit.add(ref)
    require(len(qutrit)==2248,"arbitrary-rank phase count")
    print("PASS",len(qutrit),"arbitrary-rank qutrit phase contradictions",flush=True)
    floors={}
    counts=Counter()
    todo=read("loss")
    require([x[0] for x in todo]==[k for k,d in enumerate(base) if d["records"]],
            "bad loss indices")
    for name,runs,data in (("sweep",base,todo),("extended",ext,read("extra"))):
        for key,*info in data:
            k,i=(key,0) if name=="sweep" else map(int,key.split("."))
            ref=(name,k,i)
            require(ref in keys and ref not in floors,"unknown or repeated support")
            if info==["unresolved"]:
                continue
            mode,kind,bound,proof=info
            require(mode=="merge" and kind in ("moment","conditional"),"unknown loss type")
            m=check_merge(runs[k]["records"][i]["mask"])
            check=loss.verify if kind=="moment" else loss.verify_conditional
            floor=check(m["alice"],m["bob"],loss.forbidden(m),proof)
            require(str(floor)==bound and floor>0,"wrong floor")
            floors[ref]=floor
            counts[kind]+=1
    require(counts==dict(moment=73,conditional=1077)
            and min(floors.values())==Fraction(425,33554432),"dual totals")
    require(floors["sweep",2627,0]==Fraction(9049,131072),"pending lower bound")
    require(qutrit|set(floors)==set(keys),"missing arbitrary-rank proof")
    print("PASS",dict(counts),"positive loss, minimum",min(floors.values()),
          "and",len(qutrit & set(floors)),"also with an arbitrary-rank phase proof")


def sweep(base,keys):
    expected=set()
    for m,n in SHAPES:
        expected.update(product(*(combinations_with_replacement((3,4,5),k) for k in (m,n))))
    require(len(expected)==len(base)==3123 and {profile(d) for d in base}==expected,
            "profile schedule mismatch")
    counts=Counter()
    for k,d in enumerate(base):
        p=profile(d)
        if d["status"]=="time":
            require(not d["records"],"unreported proposal")
            continue
        r,=d["records"]
        key=check_support(r,tuple(map(len,p)),5)
        require(key[:2]==p and r["turn"]==d["turns"],"wrong profile or turn")
        keys["sweep",k,0]=key
        counts[len(p[0])]+=1
        if k==2627:
            require(d["status"]==r["decision"]=="pending" and phases.discover(r["mask"]) is None,
                    "incorrect pending support")
            c={"test":["axis",0,0,4,1,3,2,4],"proofs":[]}
            require(len(tests.verify(r["mask"],c))==11,"axis witness")
        else:
            require(d["status"]=="target" and r["decision"]=="phase","bad sweep status")
            require(len(phases.verify(r["mask"],r["certificate"]))==r["pins"],"wrong pins")
    require(counts=={4:364,5:415,6:416},"sample count")
    print("PASS 3123 scheduled profiles,",dict(counts),"sampled by Alice size, 1194 phase + 1 axis",flush=True)


def extended(base,ext,keys):
    expected={(k,f) for k,d in enumerate(base) if all(set(L)=={3,4} for L in d["profile"])
              for f in (0,1)}
    require({(d["parent"],d["side"]) for d in ext}==expected and len(ext)==len(expected)==176,
            "extension schedule")
    counts=Counter()
    guarded=0
    for k,d in enumerate(ext):
        parent=base[d["parent"]]
        expanded=[l[:] for l in parent["profile"]]
        expanded[d["side"]][-1]=5
        require(d["profile"]==expanded and d["status"]=="target" and len(d["records"])==6,
                "wrong extension or sample count")
        fixed,guards=lift(parent["records"][0],expanded)
        require((len(fixed),len(guards))==(d["pins"],d["guards"]),"bad transported cut")
        guarded+=bool(guards)
        earlier=[]
        for j,r in enumerate(d["records"]):
            key=check_support(r,tuple(map(len,expanded)),5)
            require(key[:2]==profile(d),"wrong extension profile")
            keys["extended",k,j]=key
            m=r["mask"]
            check_gram(r)
            require(not violated(m,(fixed,guards)),"violated transferred clause")
            flat="".join(m["rows"])
            require(all(any(flat[t]!=v for t,v in pin.items()) for pin in earlier),"repeated cut")
            proof=r["certificate"]
            pins=tests.verify(m,proof)
            require(len(pins)==r["pins"] and proof["test"][0]==r["decision"],"invalid feedback")
            earlier.append({t:flat[t] for t in pins})
            counts[r["decision"]]+=1
    require(guarded==42 and counts==dict(phase=705,axis=351),"extension totals")
    print("PASS 176 lifts, 42 guarded,",dict(counts),"exclusions with Gram witnesses",flush=True)


if __name__=="__main__":
    base,ext=[read(n)["runs"] for n in ("sweep","extended")]
    keys={}
    sweep(base,keys)
    extended(base,ext,keys)
    require(len(set(keys.values()))==len(keys)==2251,"repeated support")
    require(len({k[:2] for k in keys.values()})==1206,"wrong profile count")
    require(sum(set(a+b)=={3,4,5} for a,b,_ in keys.values())==2025,"mixed count")
    certificates(base,ext,keys)
    print("PASS 2251 distinct labelled support exclusions in 1206 sampled profiles")
