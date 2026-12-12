#!/usr/bin/env python3
"""Adversarial re-run of track M1's sat_witness.py (claim C2), writing ONLY into this folder.

Builds graph_sat(P,B) + lex + closure CNF exactly as sat_witness.py does (imports the archived
modules read-only; run with python -B so no bytecode is written next to them), optionally with
stronger closure parameters (L, PM, PJ, expansion schema).  For each SAT model: re-evaluates every
clause, decodes, minimizes, and stores the witness for independent re-checking by recheck.py.

usage: rerun_sat.py P B [--distinct] [--L 3 --PM 2 --PJ 2 --expand 0] [--n 1] [--tag name]
"""
import argparse
import json
import os
import sys
import time

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'exact5x8'))
ROOT = os.path.abspath(os.path.join(TRACK, '..', '..', '..'))
for p in (os.path.join(ROOT, 'attack', 'exact', 'certify'), os.path.join(ROOT, 'nonmax'), TRACK):
    if p not in sys.path:
        sys.path.insert(0, p)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('P', type=int)
    ap.add_argument('B', type=int)
    ap.add_argument('--distinct', action='store_true')
    ap.add_argument('--L', type=int, default=3)
    ap.add_argument('--PM', type=int, default=2)
    ap.add_argument('--PJ', type=int, default=2)
    ap.add_argument('--expand', type=int, default=0)
    ap.add_argument('--n', type=int, default=1)
    ap.add_argument('--tag', default='')
    ap.add_argument('--timeout', type=float, default=1500.0)
    a = ap.parse_args()
    from pysat.solvers import Solver
    import graph_sat as GS
    import symbreak
    import cegar as CG
    import closure_enc as CE
    t0 = time.time()
    cnf, ids, V, cross = GS.build(a.P, a.B, None, True, False)

    def ev(u, v):
        u, v = CG.canon((tuple(u), tuple(v)))
        return ids.id(('e', u, v))
    clauses = [list(c) for c in cnf.clauses] + symbreak.clauses(a.P, ev, ids)
    enc = CE.Enc(a.P, ev, ids, a.L, a.PM, a.PJ, distinct=a.distinct, expand=a.expand)
    cl = enc.clauses()
    counts = {k: len(v) for k, v in cl.items()}
    for v in cl.values():
        clauses += v
    tag = a.tag or f'P{a.P}B{a.B}{"_d" if a.distinct else ""}_L{a.L}PM{a.PM}PJ{a.PJ}E{a.expand}'
    out = {'P': a.P, 'B': a.B, 'closure': {'L': a.L, 'PM': a.PM, 'PJ': a.PJ, 'distinct': a.distinct,
                                           'expand': a.expand},
           'schema_counts': counts, 'clauses': len(clauses), 'build_seconds': round(time.time() - t0, 1),
           'witnesses': []}
    print(json.dumps({k: v for k, v in out.items() if k != 'witnesses'}), flush=True)
    s = Solver(name='cadical195', bootstrap_with=clauses)
    fn = os.path.join(HERE, f'rerun_{tag}.json')
    for it in range(a.n):
        t = time.time()
        ok = s.solve()
        if not ok:
            out['witnesses'].append({'result': 'UNSAT' if it == 0 else 'UNSAT after previous witnesses blocked',
                                     'seconds': round(time.time() - t, 1)})
            print('UNSAT', round(time.time() - t, 1), flush=True)
            break
        model = s.get_model()
        val = set(model)
        viol = sum(1 for c in clauses if not any(l in val for l in c))
        edges, groups = GS.decode(model, ids, V, cross)
        full = sorted({CG.canon((tuple(u), tuple(v))) for u, v in edges})
        S = sorted({CG.canon((tuple(u), tuple(v))) for u, v in CG.minimize(edges, groups, a.P)})
        rec = {'result': 'SAT', 'seconds': round(time.time() - t, 1), 'clauses_violated_by_model': viol,
               'groups': [[list(u) for u in g] for g in groups],
               'model_edges': [[list(u), list(v)] for u, v in full],
               'cover_edges': [[list(u), list(v)] for u, v in S]}
        out['witnesses'].append(rec)
        print(json.dumps({k: (v if 'edges' not in k else len(v)) for k, v in rec.items()}), flush=True)
        s.add_clause([-ev(u, v) for u, v in S])
        json.dump(out, open(fn, 'w'), indent=1)
    json.dump(out, open(fn, 'w'), indent=1)
    print('wrote', fn, 'total', round(time.time() - t0, 1), 's', flush=True)


if __name__ == '__main__':
    main()
