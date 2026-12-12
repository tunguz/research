"""Standard-library replay of the incidence-search outputs, independent of SAT and SDP."""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import gzip, json

import phases, loss
from loss import indices, require

ROOT = Path(__file__).parent
RUN = ROOT/"runs"
SHAPES = [(4,11),(5,8),(6,7)]


def read(path):
    data = path.read_bytes()
    return json.loads(gzip.decompress(data) if path.suffix==".gz" else data)


def check_support(record, shape, cap):
    mask = record["mask"]
    A,B,R = mask["alice"],mask["bob"],mask["rows"]
    require([len(A),len(B)]==list(shape), "wrong shape")
    require(all(type(i) is int and 3<=i<=cap for i in A+B), "wrong slot count")
    require(len(R)==sum(A) and all(len(r)==sum(B) and not set(r)-set("01") for r in R),
            "malformed support")
    a,b=record["representatives"]
    S = [sum(1<<i for i,x in enumerate(r) if x=="1") for r in R]
    T = [(1<<len(g))-1 << g.start for g in indices(B)]
    for word in product(*indices(A)):
        common = -1
        for i in word:
            common &= S[i]
        require(any(not common & t for t in T), "classical rectangle")
    for U,X,Y,roots,other in [(R,A,B,a,b),(list(zip(*R)),B,A,b,a)]:
        require(len(roots)==sum(X), "wrong representative count")
        for i,r in enumerate(roots):
            require(type(r) is int and 0<=r<=i and roots[r]==r and U[i]==U[r],
                    "representative fails to copy support")
        for g in indices(X):
            require(len({roots[i] for i in g})==len(g), "repeated ray within setting")
        for r in U:
            require("0" in r, "unnecessary slot with no incidences")
            for g in indices(Y):
                z=sum(r[j]=="0" for j in g)
                require(z<len(g) and z<=4, "span or plane failure")
        for i,h in combinations(sorted(set(roots)),2):
            shared = {other[j] for j,(c,d) in enumerate(zip(U[i],U[h])) if c==d=="0"}
            require(len(shared)<=1, "two distinct rays have two common perpendiculars")
            counts = {sum(U[i][j]==U[h][j]=="1" for j in g) for g in indices(Y)}
            require(not {0,1}<=counts, "common Gram inconsistency")
    return tuple(A),tuple(B),tuple(R)


def key_of(mask):
    return tuple(mask["alice"]),tuple(mask["bob"]),tuple(mask["rows"])


def check_base():
    catalog = {}
    sizes = []
    for m,n in SHAPES:
        for cap in (3,4):
            name=f"{m}x{n}-c{cap}.json"
            entries=read(RUN/name)["records"]
            require(len(entries)==8,"wrong sample size")
            for i,record in enumerate(entries):
                check_support(record,(m,n),cap)
                mask=record["mask"]
                proof=phases.discover(mask)
                require(proof,"missing phase proof")
                pins=phases.verify(mask,proof)
                sizes.append(len(pins))
                catalog[name,i]=mask
    counts = Counter()
    floors = defaultdict(list)
    visited=set()
    for name,fn in [("certificates.json.gz",loss.verify),("conditional.json.gz",loss.verify_conditional)]:
        for source,i,certificate in read(ROOT/name):
            key=(source,i)
            require(key not in visited, "duplicate dual")
            visited.add(key)
            mask=catalog[key]
            v=fn(mask["alice"],mask["bob"],loss.forbidden(mask),certificate)
            counts[name]+=1
            floors[source].append(v)
    require(counts=={"certificates.json.gz":9,"conditional.json.gz":31},"loss totals")
    require({f for f,i in set(catalog)-visited}=={"5x8-c4.json"}, "unaccounted case")
    print("PASS 48 classical and quotient checks, 48 phase contradictions,",
          min(sizes),"to",max(sizes),"entries per certificate")
    print("PASS 9 Gram and 31 conditional loss duals, smallest sum by sample",
          {k:str(min(v)) for k,v in sorted(floors.items())})
    # The construction must remain admissible. The three finite-field
    # examples, though consistent over their fields, give phase conflicts.
    prev=ROOT.parent/"round43"
    for name in ("controls/cabello","controls/povm"):
        require(phases.discover(read(prev/(name+".json"))) is None, "false veto")
    for name in ("f25","f9_null","f9_unit"):
        m=read(prev/"bench"/(name+".json"))
        proof=phases.discover(m)
        require(proof and phases.verify(m,proof), "missing negative control")
    try:
        phases.verify(m,[[2*c,r] for c,r in proof])
    except ValueError:
        pass
    else:
        raise ValueError("even phase contradiction accepted")
    print("PASS phase controls and damaged proof rejection")
    return {key_of(m) for m in catalog.values()}, {key_of(catalog[k]) for k in visited}


def check_hunts():
    dispositions = {}
    unknown = set()
    counts = Counter()
    for p in sorted(RUN.glob("*.json.gz")):
        run=read(p)
        tally=Counter()
        for item in run["items"]:
            key=check_support(item,run["shape"],run["cap"])
            mask=item["mask"]
            status=item["decision"]
            if status=="phase":
                pins=phases.verify(mask,item["certificate"])
                require(len(pins)==item["pins"],"wrong clause size")
            elif status in ("moment","conditional"):
                replay=loss.verify if status=="moment" else loss.verify_conditional
                floor=replay(mask["alice"],mask["bob"],loss.forbidden(mask),item["certificate"])
                require(str(floor)==item["loss"],"bad loss")
            elif status in ("solver-unknown","open"):
                unknown.add(key)
            else:
                raise ValueError("uncertified outcome "+status)
            if status not in ("solver-unknown","open"):
                dispositions[key]=status
            tally[status]+=1
        require(dict(tally)==run["outcomes"], "status totals")
        counts.update(tally)
    print("PASS feedback runs,",dict(counts),len(dispositions),"distinct labelled exclusions,",
          len(unknown-set(dispositions)),"unresolved")
    return dispositions, unknown


if __name__=="__main__":
    phase, loss_keys = check_base()
    outcomes, unknown = check_hunts()
    require(len(outcomes)==1490 and not unknown-set(outcomes), "feedback census mismatch")
    for k,v in outcomes.items():
        (phase if v=="phase" else loss_keys).add(k)
    all_keys = phase | loss_keys
    require((len(phase),len(loss_keys),len(all_keys))==(1502,70,1532),"duplicate count mismatch")
    print("PASS",len(all_keys),"labelled supports,",len(phase),"phase and",len(loss_keys),
          "loss exclusions, overlap",len(phase & loss_keys))
    print("Counts by Alice settings and maximum Bob slot count:",
          sorted(Counter((len(a),max(b)) for a,b,_ in all_keys).items()))
