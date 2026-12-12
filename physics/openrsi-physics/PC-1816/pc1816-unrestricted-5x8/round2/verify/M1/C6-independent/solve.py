#!/usr/bin/env python3
"""Solve the independently generated formula (no lex) with a chosen pysat solver.

usage: solve.py P B|all SOLVER TIMEOUT OUTJSON [--drop group,group,...] [--proof FILE]
Groups for --drop: perp (hdef+perp+ind), pole, trans, chain (chain+chaineig), eigen (eigR+eigP).
A SAT model is re-checked clause by clause against the generated formula and, for ablations, also
evaluated against the dropped schemas (to show that the model really violates them).
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import sys
import json
import time
import threading
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen
from pysat.solvers import Solver

GROUPS = {'perp': ('hdef', 'perp', 'ind'), 'pole': ('pole',), 'trans': ('trans',),
          'chain': ('chain', 'chaineig'), 'eigen': ('eigR', 'eigP')}


def main():
    P = int(sys.argv[1])
    B = None if sys.argv[2] == 'all' else int(sys.argv[2])
    sname, tmo, out = sys.argv[3], float(sys.argv[4]), sys.argv[5]
    drop = []
    proof = None
    if '--drop' in sys.argv:
        drop = sys.argv[sys.argv.index('--drop') + 1].split(',')
    if '--proof' in sys.argv:
        proof = sys.argv[sys.argv.index('--proof') + 1]
    removed = set(x for g in drop for x in GROUPS[g])
    keep = tuple(x for x in gen.ALL_CLOSURE if x not in removed)
    t0 = time.time()
    pool, sec = gen.build(P, B, closure=keep)
    clauses = [c for k in sec for c in sec[k]]
    tb = time.time() - t0
    res = {'P': P, 'B': sys.argv[2], 'solver': sname, 'dropped': drop, 'closure_kept': keep,
           'vars': len(pool.names), 'clauses': len(clauses), 'sections': {k: len(v) for k, v in sec.items()},
           'build_s': round(tb, 1)}
    kw = {'with_proof': True} if proof else {}
    with Solver(name=sname, bootstrap_with=clauses, **kw) as S:
        timer = threading.Timer(tmo, S.interrupt)
        timer.start()
        t1 = time.time()
        r = S.solve_limited(expect_interrupt=True)
        timer.cancel()
        res['solve_s'] = round(time.time() - t1, 1)
        res['result'] = {True: 'SAT', False: 'UNSAT', None: 'TIMEOUT'}[r]
        if r is True:
            model = S.get_model()
            ms = set(l for l in model if l > 0)
            val = lambda l: (l in ms) if l > 0 else (-l not in ms)
            bad = sum(1 for c in clauses if not any(val(l) for l in c))
            res['model_violations_of_formula'] = bad
            if removed:
                pool2, sec2 = gen.build(P, B)
                # map pool2 vars to pool vars by name (vars absent from pool are unconstrained: try both)
                viol = {}
                for k in removed:
                    nv = 0
                    for c in sec2.get(k, []):
                        sat = False
                        for l in c:
                            name = pool2.names[abs(l) - 1]
                            if name in pool.m:
                                if val(pool.m[name] if l > 0 else -pool.m[name]):
                                    sat = True
                                    break
                            else:
                                sat = True       # free variable: could be set to satisfy this clause
                                break
                        if not sat:
                            nv += 1
                    viol[k] = nv
                res['dropped_schema_clauses_violated_by_model'] = viol
            edges = sorted(name[1:] for name in pool.names if name[0] == 'e' and pool.m[name] in ms)
            grps = [list(name[1:]) for name in pool.names if name[0] in ('g1', 'g2', 'g3') and pool.m[name] in ms]
            res['model_edges'] = [[list(u), list(v)] for u, v in edges]
            res['model_groups'] = [[list(w) for w in g] for g in grps]
        if proof and r is False:
            with open(proof, 'w') as f:
                for line in S.get_proof():
                    f.write(line + '\n')
            res['proof_file'] = proof
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k not in ('model_edges', 'model_groups')}), flush=True)


if __name__ == '__main__':
    main()
