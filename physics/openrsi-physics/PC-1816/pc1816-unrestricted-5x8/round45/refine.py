"""Repeat the search after extending one four-outcome input to five."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from itertools import combinations
from pathlib import Path
import gzip
import json
from time import monotonic
from profile_sat import Profile,base
from transport import impose,lift,violated
from local import filter as local_filter
from sweep import save


class Refined(Profile):
    """Add two same-party Gram graphs and simultaneous Naimark probes."""
    def __init__(self,*args,**kwargs):
        self.grams=[]
        super().__init__(*args,**kwargs)
        for (groups,_,E),M,aliases in zip(self.sides,self.grams,self.maps):
            roots=[a[i] for i,a in enumerate(aliases)]
            # Restrict both endpoints to representatives. An orthogonality
            # graph on distinct directions cannot have a four-cycle.
            edges=[[None]*len(M) for _ in M]
            for i,h in combinations(range(len(M)),2):
                z=self.new()
                edges[i][h]=edges[h][i]=z
                self.add("edge",[-roots[i],-roots[h],M[i][h],z])
            for i,h in combinations(range(len(M)),2):
                both=[]
                for j in range(len(M)):
                    if j in (i,h):
                        continue
                    t=self.new()
                    self.add("joint",[-edges[i][j],-edges[h][j],t])
                    both.append(t)
                self.amo(both)
            for g in groups:
                if len(g)>3:
                    self.probes(g,base.transpose(E)+list(M))

    def overlaps(self,E,groups):
        M=[[None]*len(E) for _ in E]
        self.grams.append(M)
        for i in range(len(E)):
            M[i][i]=self.new()
            self.add("norm",[M[i][i]])
        for i,h in combinations(range(len(E)),2):
            M[i][h]=M[h][i]=p=self.new()
            for g in groups:
                common=[]
                for j in g:
                    a,b,t=E[i][j],E[h][j],self.new()
                    self.add("and",[-t,a])
                    self.add("and",[-t,b])
                    self.add("and",[t,-a,-b])
                    common.append(t)
                self.add("gram",[-p]+common)
                for t in common:
                    self.add("gram",[p,-t]+[v for v in common if v!=t])

    def probes(self,g,columns):
        fam=local_filter.families(len(g))
        typ=[self.new() for _ in fam]
        self.add("type",typ)
        # Each observed bit pattern must belong to the same chosen family.
        for pattern in range(1<<len(g)):
            ok=[t for t,f in zip(typ,fam) if pattern in f]
            if len(ok)==len(fam):
                continue
            # A disallowed pattern rules out every incompatible type.
            bad=self.new()
            for t,f in zip(typ,fam):
                if pattern not in f:
                    self.add("type",[-t,bad])
            for col in columns:
                self.add("probe",[-bad]+[-col[i] if pattern>>k&1 else col[i]
                                         for k,i in enumerate(g)])

    def evidence(self):
        return [["".join("1" if p in self.pos else "0" for p in row) for row in M]
                for M in self.grams]


def tasks(runs):
    """Take both one-setting extensions of each doubly mixed 3/4 parent."""
    for k,source in enumerate(runs):
        if not all(set(L)=={3,4} for L in source["profile"]):
            continue
        for f in range(2):
            p=[L[:] for L in source["profile"]]
            p[f][-1]=5
            yield k,f,p,source["records"][0]


def attempt(task,seconds,target):
    k,f,p,source=task
    start=monotonic()
    sat=Refined(*p,order=False,useful=True)
    records=[]
    fixed,guards=conditions=lift(source,p)
    impose(sat,conditions)
    turns=0
    def finish(status):
        return dict(parent=k,side=f,profile=p,status=status,pins=len(fixed),guards=len(guards),
                    seconds=round(monotonic()-start,4),turns=turns,records=records,
                    words=sat.counts["alice_word"]+sat.counts["bob_word"])
    try:
        while True:
            left=seconds-(monotonic()-start)
            if left<=0:
                return finish("time")
            solved=sat.solve(left)
            if solved is None:
                return finish("time")
            if not solved:
                return finish("solver-unsat")
            turns+=1
            mask=sat.decode()
            if sat.separate_words(48):
                continue
            if violated(mask,conditions):
                raise RuntimeError("a transported phase conflict survived")
            rec=dict(turn=turns,mask=mask,representatives=sat.representatives(),gram=sat.evidence())
            records.append(rec)
            proof=local_filter.discover(mask)
            if proof is None:
                rec.update(decision="pending")
                return finish("pending")
            pins=local_filter.verify(mask,proof)
            sat.cut(pins,"feedback")
            rec.update(decision=proof["test"][0],certificate=proof,pins=len(pins))
            if len(records)>=target:
                return finish("target")
    finally:
        sat.cnf.delete()


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--seconds",type=float,default=6.)
    ap.add_argument("--target",type=int,default=6)
    ap.add_argument("--workers",type=int,default=12)
    ap.add_argument("--log",required=True)
    ap.add_argument("--save",default="runs/extended.json.gz")
    args=ap.parse_args()
    runs=json.loads(gzip.decompress(Path("runs/sweep.json.gz").read_bytes()))["runs"]
    outcomes=[]
    options=dict(seconds=args.seconds,target=args.target)
    with open(args.log,"x") as log, ProcessPoolExecutor(args.workers) as pool:
        for result in pool.map(partial(attempt,**options),tasks(runs)):
            outcomes.append(result)
            log.write(json.dumps(result,separators=(",",":"))+"\n")
            log.flush()
            if len(outcomes)%25==0:
                print(len(outcomes),sum(len(r["records"]) for r in outcomes),"samples",flush=True)
    save(args.save,dict(options=options,runs=outcomes))


if __name__=="__main__":
    main()
