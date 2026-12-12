#!/usr/bin/env python3
"""SAT proposals with exact phase clauses, archived rules and a real feasibility test."""
import argparse
from collections import Counter
from pathlib import Path
from time import monotonic
import gzip, json

from incidence import Incidence, base
from phases import discover, verify
from signed.verify import matches
from solve import rules


def cut(master, mask, pins, tag="phase"):
    # A changed profile can introduce extra summands in a common-neighbour
    # equation. Guard every learned clause by the whole active profile.
    guard = [-v if v in master.pos else v for v in master.x+master.y]
    rows = [i for g in master.a for i in g]
    cols = [j for g in master.b for j in g]
    for k in sorted(pins):
        i,j = divmod(k,len(cols))
        v = master.E[rows[i]][cols[j]]
        guard.append(-v if mask["rows"][i][j]=="1" else v)
    master.add(tag,guard)


def hunt(mask, variable=False, steps=500, seconds=60, batch=64, theory_ms=3000,
         lex=True, delayed=False, screening=False, duals=False, prefer=False):
    start = monotonic()
    now = lambda: seconds-(monotonic()-start)
    m = Incidence(mask,variable,gram=not delayed,lex=lex)
    if prefer:
        m.sparse_zeros()
    n = 0
    items = []
    def result(status):
        return dict(shape=[len(mask["alice"]),len(mask["bob"])],
                    cap=mask["alice"][0] if variable else None,
                    options=dict(steps=steps,seconds=seconds,batch=batch,theory_ms=theory_ms,
                                 lex=lex,delayed=delayed,screening=screening,duals=duals,prefer=prefer),
                    status=status,turns=n,seconds=round(seconds-now(),3),
                    clauses=dict(m.counts), outcomes=dict(Counter(r["decision"] for r in items)),
                    items=items)
    try:
        if not variable and (rules(mask) or matches(mask,active=True)):
            return result("registered input veto")
        while n < steps:
            if now()<=0:
                return result("time limit")
            outcome=m.solve(now())
            if outcome is None:
                return result("SAT interrupted")
            if not outcome:
                return result("solver-unsat")
            n+=1
            support=m.decode()
            if m.conflicts(batch):
                continue
            rec=dict(turn=n,mask=support,representatives=m.representatives())
            items.append(rec)
            cert=discover(support)
            if cert:
                pins=verify(support,cert)
                rec.update(decision="phase",certificate=cert,pins=len(pins))
                cut(m,support,pins)
                continue
            veto=rules(support)
            if veto or matches(support,active=True):
                rec.update(decision="registered",reason=veto or "six active anchors")
                m.block()
                continue
            if duals and now()>0:
                import loss, dual, conditional
                A,B,Z = support["alice"],support["bob"],loss.forbidden(support)
                for name, propose, replay in [("moment",dual.propose,loss.verify),
                                               ("conditional",conditional.propose,loss.verify_conditional)]:
                    proof = propose(A,B,Z)
                    if proof:
                        floor = replay(A,B,Z,proof)
                        rec.update(decision=name,certificate=proof,loss=str(floor))
                        cut(m,support,Z,name)
                        break
                if "decision" in rec:
                    continue
            if screening or now()<=0:
                rec.update(decision="open")
                return result("open support")
            from realize import check
            answer=check(support,max(1,min(theory_ms,int(now()*1000))))
            rec.update(decision="solver-"+answer)
            if answer!="unsat":
                return result("solver-"+answer)
            m.block()
        return result("iteration limit")
    finally:
        m.cnf.delete()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--shape",nargs=2,type=int,metavar=("M","N"))
    mode.add_argument("--mask",type=Path)
    p.add_argument("--save",type=Path,required=True,help="gzip JSON with full proposal proofs")
    p.add_argument("--cap",type=int,default=9)
    p.add_argument("--steps",type=int,default=500)
    p.add_argument("--batch",type=int,default=64)
    p.add_argument("--seconds",type=float,default=60)
    p.add_argument("--theory-ms",type=int,default=3000)
    p.add_argument("--prefer-positive",action="store_true",help="prefer fewer slots and more positive cells")
    p.add_argument("--no-lex",action="store_true")
    p.add_argument("--lazy-gram",action="store_true")
    p.add_argument("--duals",action="store_true",help="attempt integer loss certificates before Z3")
    p.add_argument("--screen",action="store_true")
    a=p.parse_args()
    if min(a.steps,a.batch,a.seconds,a.theory_ms)<=0:
        p.error("positive resource limits required")
    if a.mask and a.cap!=9:
        p.error("fixed masks specify their own slot counts")
    mask=base.template(*a.shape,a.cap) if a.shape else json.loads(a.mask.read_text())
    doc=hunt(mask,bool(a.shape),a.steps,a.seconds,a.batch,a.theory_ms,
             not a.no_lex,a.lazy_gram,a.screen,a.duals,a.prefer_positive)
    a.save.write_bytes(gzip.compress(json.dumps(doc,separators=(",",":")).encode(),mtime=0))
    print(a.save,doc["status"],doc["turns"],doc["seconds"],doc["outcomes"])


if __name__=="__main__":
    main()
