#!/usr/bin/env python3
"""Independent SAT (CaDiCaL) cross-check of the survivor claim: for every E57
six-basis orbit rep, 'some 6 conservative masks leave <= 9 words uncovered' must
be UNSAT.  For reps whose MILP survivor count s* <= 12, also check that
'<= s*-1' is UNSAT and '<= s*' is SAT (exact value)."""
import json
import os
import sys
import time
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
R = B = None


def init():
    global R, B
    import eis
    R, B = eis.e57_library()


def sat_leave(mm, nbits, k, s):
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver
    n = len(mm)
    cl = [[] for _ in range(nbits)]
    for j, m in enumerate(mm):
        x = m
        while x:
            low = x & -x
            cl[low.bit_length() - 1].append(j + 1)
            x ^= low
    cnf = [cl[w] + [n + 1 + w] for w in range(nbits)]
    top = n + nbits
    c1 = CardEnc.atmost(lits=list(range(1, n + 1)), bound=k, top_id=top, encoding=EncType.seqcounter)
    top = max(top, c1.nv)
    c2 = CardEnc.atmost(lits=list(range(n + 1, n + nbits + 1)), bound=s, top_id=top, encoding=EncType.seqcounter)
    with Solver(name='cadical195', bootstrap_with=cnf + c1.clauses + c2.clauses) as S:
        return S.solve()


def job(args):
    idx, sstar = args
    import c6lib as L
    t = time.time()
    mm = L.config_masks(R, B, idx)
    nb = 3 ** len(idx)
    rec = {'idx': list(idx), 'milp_surv6': sstar}
    rec['sat_leave_le9'] = sat_leave(mm, nb, 6, 9)
    if sstar is not None and sstar <= 12:
        rec['sat_leave_le_s-1'] = sat_leave(mm, nb, 6, sstar - 1)
        rec['sat_leave_le_s'] = sat_leave(mm, nb, 6, sstar)
    rec['time'] = time.time() - t
    return rec


def main():
    recs = [json.loads(l) for l in open(os.path.join(HERE, 'results', 'c6_reps.jsonl'))]
    recs.sort(key=lambda r: r['surv6'])
    out = os.path.join(HERE, 'results', 'sat_surv.jsonl')
    done = set()
    if os.path.exists(out):
        done = {tuple(json.loads(l)['idx']) for l in open(out)}
    todo = [(tuple(r['idx']), r['surv6']) for r in recs if tuple(r['idx']) not in done]
    print('todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(2, initializer=init) as P:
        for n, rec in enumerate(P.imap(job, todo, chunksize=1)):
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), rec, flush=True)
    print('done', flush=True)


if __name__ == '__main__':
    main()
