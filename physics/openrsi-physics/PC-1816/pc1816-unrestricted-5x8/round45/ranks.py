"""Exact-support phase contradictions when the recorded labels have arbitrary rank."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"round44"))
import phases
from loss import require


def forced(mask):
    """Which labels must have rank one in any realization of the full mask?"""
    rows=mask["rows"]
    a,b=mask["alice"],mask["bob"]
    require(len(rows)==sum(a) and all(len(r)==sum(b) and set(r)<={"0","1"}
            for r in rows),"malformed support")
    cols=list(zip(*rows))
    require(all("1" in r for r in rows+cols),"inactive label")
    # For orientation f we need the ranks on the summed (column) side.
    return [{j for j in range(len(R[0])) if len({r for r in R if r[j]=="0"})>=2}
            for R in (rows,cols)]


def eligible(proof,one):
    return all(k not in ("cancel","match") or (c in one[f] and d in one[f])
               for _,(k,f,i,h,c,d) in proof)


def verify(mask,proof):
    one=forced(mask)
    require(eligible(proof,one),"an unproved rank-one summand")
    phases.verify(mask,proof)


def discover(mask,initial=None):
    """Only use Gram terms whose middle effect is forced to be rank one."""
    one=forced(mask)
    if initial and eligible(initial,one):
        return initial
    pivots={}
    symbols={}
    for f in (0,1):
        t=phases.Table(mask,f)
        for rule in t.rules():
            kind,_,i,h,c,d=rule
            if kind in ("match","cancel") and not {c,d}<=one[f]:
                if kind!="match" or d not in one[f]:
                    continue
                # Rebase the singleton equalities on the first eligible term.
                keep=[s[0] for g in t.groups for s in
                      [[j for j in g if t.R[i][j]==t.R[h][j]=="1"]]
                      if len(s)==1 and s[0] in one[f]]
                if keep[0]==d:
                    continue
                rule=(kind,f,i,h,keep[0],d)
            expr,b=t.equation(rule)
            v={symbols.setdefault(k,len(symbols)):x for k,x in expr.items()}
            trace={rule:1}
            while v:
                k=max(v)
                if k not in pivots:
                    if abs(v[k])==1:
                        pivots[k]=v,b,trace
                    break
                w,r,used=pivots[k]
                mult=-v[k]*w[k]
                phases.add(v,w,mult)
                phases.add(trace,used,mult)
                b=(b+mult*r)%2
            if not v and b:
                proof=[[scale,list(r)] for r,scale in trace.items()]
                verify(mask,proof)
                return proof
    return None


def phase_record(r):
    if r["decision"]!="phase":
        return None
    c=r["certificate"]
    if isinstance(c,dict):
        c=c["proofs"][0]
    return c if all(rule[0]!="square" for _,rule in c) else None


if __name__=="__main__":
    from sweep import save
    import gzip,json
    out={}
    for name in ("sweep","extended"):
        records=json.loads(gzip.decompress(Path("runs",name+".json.gz").read_bytes()))["runs"]
        extra={}
        count=0
        for k,d in enumerate(records):
            for i,r in enumerate(d["records"]):
                initial=phase_record(r)
                proof=discover(r["mask"],initial)
                if proof:
                    count+=1
                    extra[f"{k}.{i}"]=proof if proof is not initial else "reuse"
        out[name]=extra
        print(name,count,"arbitrary-rank phase exclusions",flush=True)
    save("runs/ranks.json.gz",out)
